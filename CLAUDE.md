# CLAUDE.md

In this repository, if it is proved in Lean, it is considered proved. We trust Lean.

Do not second-guess a result the kernel has accepted, and do not spend effort decoupling or re-proving Lean-verified results already in this repository.

There is no `sorry`, `admit`, extra `axiom` declaration, or any other jiggery-pokery. A theorem may depend only on Lean's three standard axioms: `propext`, `Classical.choice`, and `Quot.sound`. CI enforces this (`scripts/check_hygiene.py`, `scripts/check_axioms.py`); see [`docs/building.md`](docs/building.md).

## Downloading Lean

A cloud session starts without Lean, but the download sites are open. Install it and check proofs in the session, before a push, instead of waiting for CI. From the root of the repository (about two minutes and 11 GB of disk):

```sh
curl -sSfL https://elan.lean-lang.org/elan-init.sh | sh -s -- -y --default-toolchain none
export PATH="$HOME/.elan/bin:$PATH"  # again in every new shell
lake exe cache get                   # the pinned Lean, Mathlib and Mathlib's prebuilt files
```

Then check a file, or build a module with what it imports:

```sh
lake lean FILE.lean        # any file, with this repository's options
scripts/build.sh SMAnchor  # a module of the library (this one takes four minutes)
```

- Use `lake lean`, not `lake env lean`: the second ignores the options in `lakefile.lean`, so a name that nothing declares can pass there and fail in CI.
- elan may warn that it could not check for its own update (HTTP 403). That is harmless.
- Leave the whole library to CI: a cold build takes several hours ([`docs/building.md`](docs/building.md)).
