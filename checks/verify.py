"""Run both independent finite checks and match their output."""
from pathlib import Path
import subprocess
import sys


def main():
    if not __debug__ or sys.version_info < (3, 10):
        raise SystemExit("Use Python 3.10 or later with assertions enabled")
    here = Path(__file__).resolve().parent
    blocks = []
    for name in ("geometry.py", "examples.py"):
        result = subprocess.run([sys.executable, "-IB", str(here / name)],
                                text=True, capture_output=True)
        if result.returncode or result.stderr:
            raise SystemExit(result.stderr or f"{name} exited with {result.returncode}")
        blocks.append(result.stdout)
    received = "".join(blocks)
    print(received, end="")
    if received != (here / "counts.txt").read_text(encoding="utf-8"):
        raise SystemExit("Output differs from counts.txt")


if __name__ == "__main__":
    main()
