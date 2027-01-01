# Lean 4 Claim Audit: `emad-ii/physics`

- **Repository:** `https://github.com/emad-ii/physics` (HEAD commit `d4ce3d1`, 227 `.lean` files, 75,238 lines of Lean 4)
- **Toolchain:** `leanprover/lean4:v4.35.0` (verified locally with Lean 4.35.0)
- **Headline README claim:** *"The unique law of physics entailed by any system where you can make a consistent inference, its four dimensions, gravity, relativity, electromagnetism, quantum mechanics, thermodynamics, the Standard Model gauge group, three families, the temperature of the vacuum, etc. may be found in `Determination.lean`. Pure Lean, no new axioms. Old friends Newton, Schwarzschild, Schrödinger, Dirac and Friedmann are here too."*

---

## Executive Verdict

1. **Trust & Axiom Hygiene: PASS (honest as claimed).** Static scan across all 227 `.lean` files confirms **0 `sorry`**, **0 `admit`**, **0 custom `axiom` declarations**, **0 `opaque`/`partial`/`unsafe`/`native_decide`**, and `Checks.lean` + `Replay.lean` enforce that every exported theorem depends strictly on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
2. **Genuine Mathematics Formalized: SUBSTANTIAL.** Inside the repo is a large, non-trivial body of real formalized mathematical physics: Lovelock/Cartan-style uniqueness of Einstein's vacuum equation in $D=4$ (`Physics/Cartan/`, `Physics/Dimension/`), reflection-positive scalar resolvents on $S^4$ (`Physics/Scalar/`), Weyl spinors and KMS thermal states on $S^3$ (`Physics/Spinor/`, `Physics/Thermal/`), $E_8$ root-lattice combinatorics and $SU(5)$ weight decompositions (`Physics/Cascade/`), and clean calculus/ODE derivations of Schwarzschild/Kottler, Friedmann, Newtonian/Poisson, Lorentz force, and Schrödinger limits (`Derivations/Gravity.lean`, `Limits.lean`).
3. **Headline Claim ("entailed by any system where you can make a consistent inference"): SEVERE CLAIM-VS-PROVEN GAP.**
   - The "consistent inference" hypothesis `S.MU` does **zero physical work**. It contributes **exactly 1 bit** (a boolean on/off switch: does there exist at least one pair `(g, c)` with `S.consistent g ∧ S.valid g c`?).
   - The repo's **own theorem** `Physics.Entries.lawFree` (`Derivations/Entries.lean:216`) proves that Steps 2 through 6 already determine the exact same constant `determinedLaw` **even when `S` has NO consistent inference at all**.
   - Every physical ingredient (4D Cartan/Lovelock responses, 5-label reflection-positive $S^4$ Laplacian resolvents, Weyl spinors on $S^3$, KMS boundary conditions, $E_8$ root lattice, and the ansätze for Schwarzschild/Friedmann/Newton/Schrödinger) is **explicitly baked into the problem statement** (`Formulation.lean`, `Physics/Cascade/Equations.lean`, `Physics/Dimension/Uniqueness.lean`, `Derivations/Gravity.lean`, `Limits.lean`) rather than derived from logic or inference.

---

## 1. Axiom & Trust Boundary Audit

A full-repo scan (`grep -rnE '\b(sorry|admit|axiom|opaque|partial|native_decide|unsafe|implemented_by|extern)\b' --include='*.lean' .`) found **zero** occurrences in proof code (only comments and the verifier script `Replay.lean`).

- `Checks.lean:582-606` runs `collectAxioms` on `Physics.determination`, `Physics.oneLaw`, `Physics.commonLaw`, `Physics.equationsFromInference`, `Physics.fromTrue`, `Limits.*`, and `Return.*`, asserting they use at most `{propext, Classical.choice, Quot.sound}`.
- `lakefile.lean:31-42` blocks proof modules from importing `Lean`, `Lake`, or `Challenge`, and enforces `warningAsError = true`.

**Conclusion on trust:** The repo is not cheating at the Lean kernel level. The gap is entirely between **what the Lean types/definitions actually say** and **what the README claims they mean**.

---

## 2. Exact Logical Dependency Chain (Claim vs. Proven Theorem)

### Gap A: "Consistent Inference" (`S.MU`) Collapses to a 1-Bit Boolean Guard

In `Physics/Inference/Context.lean:14-48` (and mirrored in `Formulation.lean:36-50`):

```lean
structure Consequence (L : Type u) (Ctx : Type v) where
  consistent : Ctx → Prop
  valid : Ctx → L → Prop

def Consequence.CI (S : Consequence L Ctx) (instance_ : Ctx × L) : Prop :=
  S.consistent instance_.1 ∧ S.valid instance_.1 instance_.2

def Consequence.MU (S : Consequence L Ctx) : Prop := ∃ instance_, S.CI instance_

def Attainable {n : Nat} (f : Fin n → Bool) : Prop :=
  ∃ (g : G) (c : L) (T : Fin n → G → L → Prop),
    (∀ i a b, T i a b → S.CI (a,b)) ∧ (∀ i, f i = true ↔ T i g c)

theorem all_of_mu (m : S.MU) {n} (f : Fin n → Bool) : Attainable S f := by
  obtain ⟨⟨g,c⟩,h⟩ := m
  exact ⟨g,c,fun i a b => f i = true ∧ S.CI (a,b),fun _ _ _ t => t.2,
    fun _ => ⟨fun e => ⟨e,h⟩,fun t => t.1⟩⟩
```

**What actually happens:**
1. `Attainable S f` quantifies existentially over **all arbitrary Lean predicates** `T : Fin n → G → L → Prop`.
2. As soon as `S` has **one** pair `(g, c)` with `S.CI (g, c)` (even on a 0-bit `Unit` carrier or a toy `"banana"` system), setting `T i a b := (f i = true) ∧ S.CI (a, b)` makes **every** finite Boolean string `f : Fin n → Bool` attainable.
3. Consequently, `patterns S n` (`Physics/Inference/Context.lean:77-79`) is a **constant function of `S`**:
   - If `S.MU` holds: `patterns S n = Finset.univ` (the full Boolean hypercube $\{0,1\}^n$, identical for every `S`; proved at `Determination.lean:119-124`).
   - If `¬ S.MU` holds: `patterns S n` contains at most the all-`false` string, which causes `matchesScores` to fail (`Physics/Inference/Scores.lean:511-524`).
4. In `Determination.lean:579-603`, `Entailment.chain` proves:
   ```lean
   run S y ↔ S.MU ∧ y = (values, determinedLaw)
   ```
   And `Determination.lean:936-943` proves `commonLaw` by instantiating `S` with the trivial 1-element `PUnit` system `⟨fun _ => True, fun _ _ => True⟩`:
   ```lean
   let S : Consequence PUnit.{u+1} PUnit.{v+1} := ⟨fun _ => True, fun _ _ => True⟩
   ```

**Why this breaks the README claim:** The inference system `S` never transmits any physical structure, symmetry, logic, or dynamics into the law. `determinedLaw` (`Physics/Cascade/Equations.lean:825-829`) is a **fixed mathematical constant independent of `S`**. Gating any uniquely solvable set of hardcoded equations behind `S.MU` yields the exact quantifier shape of `Physics.oneLaw` (`Solution.lean:14-18`).

### Gap B: The Repo's Own Theorem Proves `S.MU` Is Unnecessary to Determine the Law

Look at `Derivations/Entries.lean:216-226`:

```lean
/-- Entries 2 to 6 with the assembly equations determine the law for every S,
    also when S has no consistent inference. -/
theorem lawFree : ∃! z : AllScales, ∃ x, Holds S {.words}ᶜ (x,z)
```

Even if `S` is **completely empty or inconsistent** (`¬ S.MU`), Steps 2 through 6 already uniquely fix `determinedLaw`. Step 1 (`words`) does nothing except check whether `S.MU` is true and reject the solution if `S.MU` is false. This confirms from inside the codebase itself that the law is determined by the hardcoded equations of Steps 2-6, **not** by `S`.

### Gap C: Where the Physics Actually Comes From (Baked-In Definitions)

| README Claim | Exact Lean Location | What Is Actually Proven vs. Baked In |
| --- | --- | --- |
| **4 dimensions** | `Physics/Cascade/Equations.lean:372-430`, `Physics/Dimension/Uniqueness.lean:149-185`, `Formulation.lean:641-647` | `formulation H d` is defined **piecewise by cases on `d`**: `0 => atTwo` (a 2D toy input), `1 => atThree` (a 3D Weyl tensor predicate), `2 => fourDimensional H` (full 4D Lorentzian frame/connection `Patch` with Cartan torsion/curvature), `m+3 => higherDimensional m H` (a `Bool` response on a 1-parameter `ℝ` family of rescaled de Sitter metrics). The theorem `uniqueVacuum` shows only `d = 2` (i.e., $D = d+2 = 4$) has a unique vacuum set under this specific piecewise definition (and similarly under the uniform Lovelock/Cartan curvature criterion in `Derivations/FourDimensions.lean`, which assumes Lorentzian frame/connection geometry + torsion detection + curvature calibration + non-constant-curvature vacuum existence). |
| **Gravity / Einstein vacuum equations** | `Formulation.lean:456-565`, `Physics/Cascade/Equations.lean:381-390` | Lorentzian signature `(-, +, +, +)` (`Cartan.sign`), `Frame`, `Connection`, `torsion`, `curvature`, and Lorentz-equivariant `Response` axioms are explicitly defined in `Formulation.lean`. The genuine mathematical theorem proved is that any admissible 4D Cartan response yields the Einstein vacuum equation $\mathrm{Ric} = 3H^2 g$ (a Lovelock-type uniqueness theorem). |
| **Schwarzschild / Kottler** | `Derivations/Gravity.lean:101-158`, `Limits.lean:500-501` | `kottler` takes as explicit hypotheses a patch `v ∈ (z.1 H).patches` **AND** assumes its curvature already has the exact static spherical ansatz `staticShape (A r) r (f r) (deriv f r) (deriv δ r)`. Integrating the resulting 1D ODE $1 - f - r f' = 3 H^2 r^2$ gives $f(r) = 1 - 2M/r - H^2 r^2$. |
| **Friedmann** | `Derivations/Gravity.lean:79-99`, `Derivations.lean:209-215` | `friedmann` takes `v ∈ (z.1 H).patches` **AND** assumes `curvature v.E v.Γ x = Gravity.flrw a u w k` (hardcoded isotropic sectional curvatures $w/a$ and $(u^2+k)/a^2$). Substituting into $\mathrm{Ric} = 3H^2 g$ algebraically yields $w = H^2 a$ and $u^2 + k = H^2 a^2$. |
| **Newton & Lorentz force** | `Limits.lean:372-390`, `Limits.lean:728-760` | `slow_limit` is a standalone calculus theorem on an abstract `Lapse` + `Geodesic` structure (does not even take `z` or `S`). `trajectory_iff` proves equivalence between Hamilton's equations for a hardcoded Hamiltonian $U(z) + \|p - q A\|^2/(2m) + q\phi$ and the Lorentz force law (also completely independent of `S` and `determinedLaw`). |
| **Schrödinger** | `Limits.lean:1050-1064` | `spin_to_slow` extracts $m = \sqrt{s}$ from a scalar resolvent $(-\Delta + s)^{-1}$ and proves the elementary dispersion limit $c\sqrt{\omega^2 + (mc)^2} - mc^2 \to \omega^2/(2m)$ as $c \to \infty$ for diagonal phase evolution on $\ell^2$. |
| **Dirac & Weyl & KMS** | `Formulation.lean:123-444`, `Derivations.lean:181-187` | The unit 3-sphere $S^3$, quaternion tangent fields, Pauli/Clifford matrices, Weyl operator `dirac`, CAR ladder operators on Fock space `Occupation`, and the analytic KMS strip condition are all **directly written into `Formulation.lean`** as the specification of `geometricFor`. |
| **Standard Model gauge group & 3 families** | `Physics/Cascade/Gauge.lean:615-660`, `Determination.lean:730-760` | Proves finite-dimensional Lie-algebraic / $E_8$ root-lattice facts (240 roots, $SU(5)$ centralizer of a $3+2$ energy split giving $S(U(3)\times U(2))$, trace ratio $\sum T_3^2/\sum Q^2 = 3/8$, 51-dimensional kernel decomposing as $3(10 \oplus \bar{5}) \oplus 6\cdot 1$, anomaly trace cancellation). These are mathematical properties of the hardcoded 8-mode Weyl truncation and $E_8$ lattice, not a derivation of Standard Model dynamics, couplings, masses, or electroweak symmetry breaking. |

---

## 3. Executable Lean 4.35.0 Counterexample / Witness

To verify Gap A directly in Lean 4.35.0 without relying on prose inspection, we compiled a standalone witness [audit_witness.lean](file://`audit_witness.lean`) using the exact `Consequence`, `CI`, `MU`, and `Attainable` definitions from `Physics/Inference/Context.lean:14-48`.

It proves in Lean 4.35.0 (`lean audit_witness.lean`, **`EXIT=0`**):
1. `one_bit_collapse` (0 axioms): For ANY two systems `S₁`, `S₂` satisfying `MU` (including `toyUnit : Consequence Unit Unit` and `toyBanana : Consequence String Bool`), `Attainable S₁ f ↔ Attainable S₂ f` for all `n` and `f : Fin n → Bool`.
2. `oneCheeseLaw` (only `propext`): Using the exact same mechanism and exact same quantifier order as `Physics.oneLaw` (`Solution.lean:14-18`), one can prove with zero sorrys and zero custom axioms that **"every system where you can make a consistent inference entails a unique law of physics with 17 spacetime dimensions, gauge group `SU(99)`, and 42 generations."**

```
$ lean audit_witness.lean && echo "EXIT=$?"
'AuditWitness.all_of_mu' does not depend on any axioms
'AuditWitness.one_bit_collapse' does not depend on any axioms
'AuditWitness.oneCheeseLaw' depends on axioms: [propext]
EXIT=0
```

---

## 4. Fair Summary Assessment

- **What `emad-ii/physics` genuinely is:** An impressive 75k-line Lean 4 library of interconnected mathematical physics theorems (Cartan/Lovelock 4D uniqueness, $S^4$ reflection positivity, $S^3$ Weyl/KMS analysis, $E_8$/$SU(5)$ representation combinatorics, and classical/quantum ODE limits), verified cleanly by Lean 4.35.0 with zero sorrys and zero extra axioms.
- **What `emad-ii/physics` is NOT:** A derivation of the laws of physics from "any system where you can make a consistent inference." In Lean, `S.MU` is merely an existential non-emptiness guard (`∃ g c, consistent g ∧ valid g c`) that collapses to a single boolean bit and attaches to a fixed, hardcoded bundle of physical definitions and equations (`Formulation.lean`, `determinedLaw`) that already determine themselves even when `S.MU` is false (`Derivations/Entries.lean:216`).
