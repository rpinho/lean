![rpinho/lean: Formal Verification & Lean 4 Proofs](assets/social_preview.png)

# lean

**Formal verification & Lean 4 proofs hub.**

This repository indexes standalone Lean 4 projects covering formal math proof golf, Solana on-chain Lean vaults compiled to sBPF via `lean-svm`, independent cryptographic kernel audits, and machine-checked proofs and disproofs of open conjectures.

All existing standalone repositories remain live at their original URLs so published links and citations stay intact. Going forward, new formal verification studies and Lean 4 proof packets will be added as subfolders inside this hub.

**Author:** Ricardo Pinho ([ORCID 0009-0006-2744-2599](https://orcid.org/0009-0006-2744-2599)) · **X:** [`@rpinho_sci`](https://x.com/rpinho_sci) · **License:** [CC-BY-4.0](LICENSE)

Sister hubs: [biology](https://github.com/rpinho/biology) · [math](https://github.com/rpinho/math) · [physics](https://github.com/rpinho/physics) · [space](https://github.com/rpinho/space) · [earth](https://github.com/rpinho/earth) · [history](https://github.com/rpinho/history) · [science](https://github.com/rpinho/science) · [oss](https://github.com/rpinho/oss) · [aliens](https://github.com/rpinho/aliens)

## Indexed Lean 4 Repositories (7 Releases)

| Project | Summary | License | Repository |
|---|---|---|---|
| **Lean Golf** | Shortest Lean 4 proofs: a leaderboard for formal math and AI agents covering about 2,000 theorems from miniF2F, PutnamBench, Compfiles, and ProofNet. Point your agent at `AGENTS.md`. | Apache-2.0 | [`lean-golf`](https://github.com/rpinho/lean-golf) |
| **Lean Math Bounty** | Formally verified Solana on-chain Math Bounty Vault for Tao's `C_100` unit-triangle-free problem, built in Lean 4 on `lean-svm` (1,393 theorems, 0 `sorry`, LiteSVM-tested). | MIT | [`lean-math-bounty`](https://github.com/rpinho/lean-math-bounty) |
| **Lean Sealed Auction** | Formally verified Solana sealed-bid commit-reveal auction written in Lean 4 and compiled to sBPF v3 with `lean-svm` (1,187 theorems, 0 `sorry`, LiteSVM-tested). | MIT | [`lean-sealed-auction`](https://github.com/rpinho/lean-sealed-auction) |
| **Claude Crypto Notes Audit** | Independent Lean 4 kernel replay and claim audit of `anthropics/crypto-notes` (223-note census plus executable witnesses). | Open repo | [`claude-crypto-notes`](https://github.com/rpinho/claude-crypto-notes) |
| **Erdős #597 Books** | Lean-checked proof packets for Erdős Problem #597 (`omega_1^2 -> (omega_1*omega, K_{1,1,m})^2`, `K_4 - e` and `C_4`). | Open repo | [`erdos-597-books`](https://github.com/rpinho/erdos-597-books) |
| **Projective Face-Magic Proof** | Lean 4 proof and exact verifier for Curran (2026) Conjecture 1 (`openproblems.space #715540053708`). | Open repo | [`openproblems-715540053708-projective-face-magic`](https://github.com/rpinho/openproblems-715540053708-projective-face-magic) |
| **Secant Coloring Disproof** | Lean 4 disproof and exact certificates for Ghazal (2026) Problem 1 and Conjecture 1 (`openproblems.space #720240430905`). | Open repo | [`openproblems-720240430905-secant-coloring`](https://github.com/rpinho/openproblems-720240430905-secant-coloring) |

## Verification & AI Disclosure

These repositories contain open-source Lean 4 formalizations and audits directed by Ricardo Pinho and executed with AI research agents. Machine-checked theorems are verified by the Lean 4 kernel (0 `sorry` where stated in each repository); they are not peer-reviewed journal articles.
