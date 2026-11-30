"""Runner: python3 -I -B run.py <verifier_dir> <script.py> [args...]
Adds only the named verifier directory to sys.path (because -I drops the script dir)."""
import os, runpy, sys
d = os.path.abspath(sys.argv[1]); script = os.path.join(d, sys.argv[2])
sys.path.insert(0, d)
sys.argv = [script] + sys.argv[3:]
runpy.run_path(script, run_name="__main__")
