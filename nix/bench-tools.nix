# Benchmark-conversion tools. Called from flake.nix as
#   benchTools = import ./nix/bench-tools.nix { inherit pkgs mathsat; };
# and exposes `pymathsat` (MathSAT's Python bindings), `vmt-tools` and
# `btor2vmt` (vmt-tools' BTOR2 -> VMT converter, as a command).
{ pkgs, mathsat }:
let
  inherit (pkgs) lib stdenv;
  python = pkgs.python3;

  # The flake's `mathsat` installs only include/ and lib/; the bindings'
  # sources live in python/ of the same release tarball.
  pymathsat = python.pkgs.buildPythonPackage {
    pname = "mathsat";
    version = mathsat.version;
    src = mathsat.src;
    pyproject = true;
    build-system = [ python.pkgs.setuptools ];
    buildInputs = [ pkgs.gmp ];
    preBuild = ''
      cd python
      substituteInPlace setup.py \
        --replace-fail "MATHSAT_DIR = '..'" "MATHSAT_DIR = '${mathsat}'" \
        --replace-fail "version='0.1'" "version='${mathsat.version}'"
    '';
    # setup.py only lists the extension; ship the SWIG shadow module too.
    postInstall = ''
      cp mathsat.py $out/${python.sitePackages}/
    '';
    env.NIX_LDFLAGS = "-L${lib.getLib pkgs.gmp}/lib";
    pythonImportsCheck = [ "mathsat" ];
  };

  vmt-tools = stdenv.mkDerivation {
    pname = "vmt-tools";
    version = "0.4";
    # Unversioned URL upstream; the hash pins the 0.4 contents.
    src = pkgs.fetchurl {
      url = "https://es-static.fbk.eu/people/griggio/ic3ia/vmt-tools-latest.tar.gz";
      hash = "sha256-ONSO8xuyx4K3DPi6cJHOEVZsY2395LwV42sIjIewbfc=";
    };
    dontBuild = true;
    installPhase = ''
      mkdir -p $out/share/vmt-tools
      cp *.py $out/share/vmt-tools/
    '';
  };

  pyenv = python.withPackages (_: [ pymathsat ]);

  btor2vmt = pkgs.writeShellScriptBin "btor2vmt" ''
    # Reads BTOR2 on stdin, writes VMT on stdout.
    export PYTHONPATH=${vmt-tools}/share/vmt-tools
    exec ${pyenv}/bin/python3 ${vmt-tools}/share/vmt-tools/btor2vmt.py "$@"
  '';
in
{
  inherit pymathsat vmt-tools btor2vmt;
}
