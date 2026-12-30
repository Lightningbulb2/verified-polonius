# What the scripts download and build

This folder is empty at first, except for this file. Git ignores everything else in it, and you can delete it at any time: the
scripts make again what they need. To use another folder, set `VP_SCRATCH` (see [docs/usage.md](../docs/usage.md#settings)).

| | | size | made by |
|---|---|---|---|
| `vp-rustc/1.101.0/toolchain/bin/vp-rustc` | Rust 1.101.0 with the verified checker inside. `rustc` beside it is the released one | 1.5 GB | `verified-polonius/rustc/build.sh` |
| `cargo-home/`, `target*/`, `fuzz-work/` | what cargo and the tests download and build | up to 1 GB | most scripts |
| `corpus/mini.vpb`, `corpus/ui.vpb` | facts of seven crates and of rustc's own tests, for `bench/run.sh` | 50 MB | `verified-polonius/corpus/build.sh mini`, `corpus/ui.py` |
| `corpus/crates/` | facts of 1,279 packages, for `bench/run.sh crates` | 3.4 GB | `verified-polonius/corpus/build.sh crates`, about an hour |

You can put two things here yourself:

* `lean-4.29.0-linux/`: Lean, unpacked from the [official release](https://github.com/leanprover/lean4/releases/tag/v4.29.0), if
  you do not use elan;
* `local.sh`: settings for your computer, such as `export VP_RUST=/path/to/rust/bin`. The scripts in `verified-polonius/` read it.
