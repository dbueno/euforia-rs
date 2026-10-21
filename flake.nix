{
  description = "euforia-rs: a Rust port of the euforia model checker";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";
    utils.url = "github:numtide/flake-utils";
    # The C++ reference implementation, pinned to the commit checked out in
    # ./euforia. Used for differential testing against the Rust port.
    euforia-src = {
      url = "github:dbueno/euforia/1833ce6d6c645ca41fb21026ec87e896d9e5257d";
      flake = false;
    };
  };

  outputs =
    {
      self,
      nixpkgs,
      utils,
      euforia-src,
    }:
    utils.lib.eachDefaultSystem (
      system:
      let
        pkgs = import nixpkgs { inherit system; };
        inherit (pkgs) lib stdenv;

        # euforia's CMake asks for Z3 4.x; both implementations use this one so
        # differential runs share a solver.
        z3 = pkgs.z3.overrideAttrs (old: rec {
          version = "4.16.0";
          src = pkgs.fetchFromGitHub {
            owner = "Z3Prover";
            repo = "z3";
            rev = "z3-${version}";
            hash = "sha256-DnhX3kxggnFmyYwXEPBsBA1rh4oor1oIJR5TMJk/jvc=";
          };
        });

        mathsat = stdenv.mkDerivation rec {
          pname = "mathsat";
          version = "5.6.19";
          src =
            {
              aarch64-darwin = pkgs.fetchurl {
                url = "https://mathsat.fbk.eu/release/mathsat-${version}-macos.tar.gz";
                hash = "sha256-1x+Tr+E9lLz8WL7cxPxv9Gl0FN8bqVGwnetmuvHeYsc=";
              };
              x86_64-darwin = pkgs.fetchurl {
                url = "https://mathsat.fbk.eu/release/mathsat-${version}-macos.tar.gz";
                hash = "sha256-1x+Tr+E9lLz8WL7cxPxv9Gl0FN8bqVGwnetmuvHeYsc=";
              };
              aarch64-linux = pkgs.fetchurl {
                url = "https://mathsat.fbk.eu/release/mathsat-${version}-linux-aarch64.tar.gz";
                hash = lib.fakeHash;
              };
              x86_64-linux = pkgs.fetchurl {
                url = "https://mathsat.fbk.eu/release/mathsat-${version}-linux-x86_64.tar.gz";
                hash = lib.fakeHash;
              };
            }
            .${system};
          dontBuild = true;
          dontFixup = true;
          installPhase = ''
            mkdir -p $out
            cp -r include lib $out/
          '';
        };

        # fmt 7.3.1's test suite trips on case-insensitive filesystems.
        fmt = (pkgs.callPackage "${euforia-src}/fmtlib.nix" { }).overrideAttrs (old: {
          doCheck = false;
          cmakeFlags = old.cmakeFlags ++ [ "-DFMT_TEST=OFF" ];
        });
        # Upstream's propagate-const.nix tracks a moving branch; pin a commit.
        propagateConst = stdenv.mkDerivation {
          pname = "propagate_const";
          version = "1.0.0";
          src = pkgs.fetchFromGitHub {
            owner = "jbcoe";
            repo = "propagate_const";
            rev = "dd8723deb19e3ac2e34ec1fb91c9bd641872f0f6";
            hash = "sha256-8Bwih3twSrB6TmHJ5SNWQUvQ/Ffp3Z0XJ6KDqDcJeZw=";
          };
          nativeBuildInputs = [ pkgs.cmake ];
          cmakeFlags = [
            "-DBUILD_TESTING=OFF"
            "-DENABLE_SANITIZERS=OFF"
          ];
        };

        outputCheck = pkgs.python3.pkgs.buildPythonApplication rec {
          pname = "OutputCheck";
          version = "0-unstable-eab62a5";
          pyproject = true;
          build-system = [ pkgs.python3.pkgs.setuptools ];
          src = pkgs.fetchFromGitHub {
            owner = "stp";
            repo = "OutputCheck";
            rev = "eab62a5dd5129f6a4ebfbe4bbe41d35611f7c48d";
            sha256 = "0pbqnamnixx7gagcfw9l9jvw1rafkqnv9rvg25zk1sps76b4ngnh";
          };
          doCheck = false;
          postPatch = ''
            substituteInPlace setup.py --replace-fail "version.get_git_version()" "'0.0.0'"
          '';
        };

        # Griggio's IC3IA VMT benchmarks; bench/ic3ia-bv.tsv is relative to
        # this directory.
        ic3ia-benchmarks = pkgs.runCommand "ic3ia-vmt-benchmarks" {
          src = pkgs.fetchurl {
            url = "https://es-static.fbk.eu/people/griggio/papers/vmt-benchmarks.tar.bz2";
            hash = "sha256-eLs4QIXWXivzFmNqy6wypadsW/pF3Gh2Cr/jJkpDwSo=";
          };
        } "mkdir -p $out && tar xjf $src -C $out";

        libllvm = pkgs.llvmPackages_18.libllvm;

        # The C++ reference euforia, built from the pinned upstream source.
        euforia-ref = stdenv.mkDerivation {
          pname = "euforia-ref";
          version = "1.0";
          src = euforia-src;
          # Fixes for current libc++ and LLVM 18 (llvm::Optional is gone).
          patches = [ ./nix/euforia-ref.patch ];
          nativeBuildInputs = [
            pkgs.cmake
            pkgs.ninja
            pkgs.git
          ];
          buildInputs = [
            pkgs.bzip2
            pkgs.boost
            z3
            libllvm
            pkgs.boolector
            pkgs.gmp
            mathsat
            fmt
            propagateConst
          ];
          cmakeFlags = [
            "-DCMAKE_BUILD_TYPE=Release"
            "-DLLVM_DIR=${libllvm.dev}/lib/cmake/llvm"
            "-DZ3_DIR=${z3.dev}/lib/cmake/z3"
            "-DMATHSAT_DIR=${mathsat}"
            "-DBoolector_DIR=${pkgs.boolector}"
            "-Dpropagate_const_DIR=${propagateConst}/lib/cmake/propagate_const"
            "-Dfmt_DIR=${fmt}/lib/cmake/fmt"
          ];
        };

        euforia-rs = pkgs.rustPlatform.buildRustPackage {
          pname = "euforia-rs";
          version = "0.1.0";
          src = lib.cleanSourceWith {
            src = ./.;
            filter =
              path: type:
              let
                base = baseNameOf path;
              in
              !(lib.elem base [
                "euforia"
                "target"
                "result"
              ]);
          };
          cargoLock.lockFile = ./Cargo.lock;
          nativeBuildInputs = [
            pkgs.pkg-config
            pkgs.rustPlatform.bindgenHook
          ];
          buildInputs = [ z3 ];
          # Tests that need the reference binary or external benchmarks are
          # skipped automatically when those are absent.
          doCheck = true;
        };
        benchTools = import ./nix/bench-tools.nix { inherit pkgs mathsat; };
      in
      {
        packages = {
          default = euforia-rs;
          inherit
            euforia-rs
            euforia-ref
            mathsat
            outputCheck
            ic3ia-benchmarks
            ;
          inherit (benchTools) btor2vmt pymathsat;
        };

        devShells.default = pkgs.mkShell {
          inputsFrom = [ euforia-rs ];
          packages = [
            pkgs.cargo
            pkgs.rustc
            pkgs.rustfmt
            pkgs.clippy
            pkgs.rust-analyzer
            pkgs.lit
            pkgs.hyperfine
            pkgs.parallel
            euforia-ref
            outputCheck
          ];
          RUST_SRC_PATH = pkgs.rustPlatform.rustLibSrc;
          EUFORIA_REF = "${euforia-ref}/bin/euforia";
          EUFORIA_SRC = "${euforia-src}";
          IC3IA_BENCHMARKS = "${ic3ia-benchmarks}";
        };
      }
    );
}
