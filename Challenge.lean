module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-!
# Cancellation across the three balanced cuts of four-party code tensors

Each branch contracts six shared labels by four complex coefficient tables.
A bound B in bits means that the product of the six dimensions is at most
2^B in each branch. The dimensions can change from branch to branch.

Each branch is assigned to a balanced cut of least crossing capacity.
The three group sums constrain squared fidelity even when amplitudes have
arbitrary phases. A strict deficit in the finite bound forces a negative
angle cosine between two nonzero group sums, quantified by forced_pair.

With nonnegative real inner products between distinct branches, the eventual
lower bound on normalized cost is 3. One star attains it at every dimension.
The unrestricted asymptotic optimum is outside these claims.
-/

noncomputable section
open Finset
open scoped ComplexConjugate
namespace ThreeCuts
variable {I Ω U : Type} [Fintype I] [Fintype Ω] [Fintype U]

/-- Squared Frobenius norm of the amplitude table. -/
def mass (x : Ω → ℂ) : ℝ := ∑ w, ‖x w‖ ^ 2
/-- Hermitian inner product, conjugate-linear in the first argument. -/
def ip (y x : Ω → ℂ) : ℂ := ∑ w, conj (y w) * x w

section Chart
variable [DecidableEq I]

/-- After an indicated reindexing of the entries, the target is the identity matrix. -/
def diag (e : I × I ≃ Ω) (T : Ω → ℂ) : Prop :=
  ∀ i j, T (e (i,j)) = if i = j then 1 else 0

end Chart

/-- Coherent sum of all vectors assigned to one index. Empty groups contribute zero. -/
def group {J : Type} [DecidableEq J] (g : U → J) (x : U → Ω → ℂ)
    (j : J) : Ω → ℂ := ∑ u with g u = j, x u

/-- The output indices in party order 1, 2, 3, 4. -/
abbrev Four (A : Type) := (A × A) × (A × A)
/-- The three unordered balanced cuts 12|34, 13|24 and 14|23, respectively. -/
inductive Cut
  | ab
  | ac
  | ad
  deriving DecidableEq

/-- The three cuts are listed once each. -/
instance : Fintype Cut :=
  ⟨{.ab,.ac,.ad}, by intro j; cases j <;> simp⟩

/-- Reindex the entries as a matrix for the specified cut. Apply P to the
column label before putting all four symbols back in party order. -/
def chart {A : Type} (P : Cut → Equiv.Perm (A × A)) (j : Cut) : Four A ≃ Four A :=
  let re : Four A ≃ Four A :=
    match j with
    | .ab => Equiv.refl _
    | .ac => ⟨fun ((a,c),b,d) => ((a,b),c,d),fun ((a,b),c,d) => ((a,c),b,d),
        fun _ => rfl, fun _ => rfl⟩
    | .ad => ⟨fun ((a,d),b,c) => ((a,b),c,d),fun ((a,b),c,d) => ((a,d),b,c),
        fun _ => rfl, fun _ => rfl⟩
  (Equiv.prodCongr (Equiv.refl _) (P j)).trans re

/-- One four-party network. The edge dimensions a, b, c, d, p, q correspond
to edges 12, 34, 13, 24, 14, 23, respectively. The four tables give the
coefficients of arbitrary local linear maps. Dimension one allows an absent
edge. Dimension zero is also admitted and gives the zero tensor. -/
structure Branch (A : Type) where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  p : ℕ
  q : ℕ
  f₁ : Fin a → Fin c → Fin p → A → ℂ
  f₂ : Fin a → Fin d → Fin q → A → ℂ
  f₃ : Fin b → Fin c → Fin q → A → ℂ
  f₄ : Fin b → Fin d → Fin p → A → ℂ

namespace Branch
variable {A : Type}

/-- The labels on edges 12 and 34. -/
abbrev Ax (b : Branch A) := Fin b.a × Fin b.b
/-- The labels on edges 13 and 24. -/
abbrev Bx (b : Branch A) := Fin b.c × Fin b.d
/-- The labels on edges 14 and 23. -/
abbrev Cx (b : Branch A) := Fin b.p × Fin b.q
/-- All six edge labels. -/
abbrev W (b : Branch A) := b.Ax × b.Bx × b.Cx

/-- Product of the four local coefficients for one assignment of the labels. -/
def mon (b : Branch A) (w : b.W) (x : Four A) : ℂ :=
  b.f₁ w.1.1 w.2.1.1 w.2.2.1 x.1.1 *
  b.f₂ w.1.1 w.2.1.2 w.2.2.2 x.1.2 *
  b.f₃ w.1.2 w.2.1.1 w.2.2.2 x.2.1 *
  b.f₄ w.1.2 w.2.1.2 w.2.2.1 x.2.2

/-- Summation over the shared edge labels gives the amplitude in each output entry. -/
def value (b : Branch A) (x : Four A) : ℂ := ∑ w, b.mon w x
/-- Product of edge dimensions. Its binary logarithm is the bit cost for positive dimensions. -/
def cost (b : Branch A) : ℕ := (b.a*b.b)*(b.c*b.d)*(b.p*b.q)
/-- Product of the four dimensions crossing the cut. -/
def cap (b : Branch A) : Cut → ℕ
  | .ab => (b.c*b.d)*(b.p*b.q)
  | .ac => (b.a*b.b)*(b.p*b.q)
  | .ad => (b.a*b.b)*(b.c*b.d)


/-- A cut of minimum capacity. Ties go to ab, then ac, then ad. -/
def best (b : Branch A) : Cut :=
  if b.cap .ab ≤ b.cap .ac then
    if b.cap .ab ≤ b.cap .ad then .ab else .ad
  else if b.cap .ac ≤ b.cap .ad then .ac else .ad


end Branch

variable {A : Type} [Fintype A] [DecidableEq A]
/-- The coherent sum over all branches. -/
def total (b : U → Branch A) : Four A → ℂ := ∑ u, (b u).value
/-- Sum of the branches assigned to a particular cut by the minimum rule. -/
def Z (b : U → Branch A) (j : Cut) : Four A → ℂ :=
  group (fun u => (b u).best) (fun u => (b u).value) j

/-- Each balanced flattening is a permutation matrix. For a code indicator,
any two positions therefore specify exactly one codeword, and conversely. -/
def MDS (T : Four A → ℂ) : Prop :=
  ∃ P : Cut → Equiv.Perm (A × A), ∀ j, diag (chart P j) T

/-- Squared normalized overlap. If either argument vanishes, Lean division gives zero. -/
def fidelity (T X : Four A → ℂ) : ℝ := ‖ip T X‖^2 / (mass X * mass T)

/-- Sum of branch Frobenius norms divided by the norm of the coherent sum. -/
def kappa (b : U → Branch A) : ℝ :=
  (∑ u, Real.sqrt (mass (b u).value)) / Real.sqrt (mass (total b))

/-- Take n tensor copies and group the symbols by party using a common alphabet bijection. -/
def copies {n : ℕ} {W : Type} (T : Four A → ℂ) (f : W ≃ (Fin n → A)) (x : Four W) : ℂ :=
  ∏ k, T ((f x.1.1 k, f x.1.2 k),f x.2.1 k,f x.2.2 k)

open Filter Topology

omit [Fintype A] in
/-- Taking grouped tensor powers preserves the three permutation flattenings. -/
theorem copies_mds {n : ℕ} {W : Type} [DecidableEq W] {T : Four A → ℂ}
    (hT : MDS T) (f : W ≃ (Fin n → A)) : MDS (copies T f) := by sorry

/-- Squared fidelity is bounded by the branch count times the common
capacity bound times the total squared norms of the three sums, divided by
the squared norms of the output and target. -/
theorem grouped_fidelity {T : Four A → ℂ} (hT : MDS T) (b : U → Branch A)
    (B : ℝ) (hc : ∀ u, ((b u).cost : ℝ) ≤ (2:ℝ)^B) :
    fidelity T (total b) ≤
      (Fintype.card U : ℝ) * (2:ℝ)^(2*B/3) * (∑ j, mass (Z b j)) /
        (mass (total b) * (Fintype.card A : ℝ)^2) := by sorry

/-- The alternative bound uses the squared ratio of the sum of branch
norms to the output norm. There is no extra factor for the branch count. -/
theorem kappa_fidelity {T : Four A → ℂ} (hT : MDS T) (b : U → Branch A)
    (B : ℝ) (hc : ∀ u, ((b u).cost : ℝ) ≤ (2:ℝ)^B) :
    fidelity T (total b) ≤ (kappa b)^2 * (2:ℝ)^(2*B/3) / (Fintype.card A : ℝ)^2 := by sorry

/-- A saving beyond the threshold set by δ forces two distinct nonzero
groups with real normalized inner product strictly below −(1−δ)/2. -/
theorem forced_pair {T : Four A → ℂ} (hT : MDS T) (b : U → Branch A)
    (B δ : ℝ) (hc : ∀ u, ((b u).cost : ℝ) ≤ (2:ℝ)^B)
    (hx : 0 < mass (total b)) (hd : 0 < δ) (hd' : δ ≤ 1)
    (gap : (Fintype.card U : ℝ) * (2:ℝ)^(2*B/3) <
      δ * (Fintype.card A : ℝ)^2 * fidelity T (total b)) :
    ∃ i j, i ≠ j ∧ 0 < mass (Z b i) ∧ 0 < mass (Z b j) ∧
      2 * (ip (Z b i) (Z b j)).re <
        -(1-δ) * Real.sqrt (mass (Z b i)) * Real.sqrt (mass (Z b j)) := by sorry

/-- A nonnegative sum of real cross terms between different groups
suffices to drop the factor measuring cancellation. -/
theorem group_nonnegative_fidelity {T : Four A → ℂ} (hT : MDS T) (b : U → Branch A)
    (B : ℝ) (hc : ∀ u, ((b u).cost : ℝ) ≤ (2:ℝ)^B)
    (hn : 0 ≤ ∑ j, ∑ k with j ≠ k, (ip (Z b j) (Z b k)).re)
    (hx : 0 < mass (total b)) :
    fidelity T (total b) ≤
      (Fintype.card U : ℝ) * (2:ℝ)^(2*B/3) / (Fintype.card A : ℝ)^2 := by sorry

/-- For any fixed positive fidelity threshold, subexponentially many
branches and pairwise nonnegative real overlaps, normalized bit cost
is eventually at least 3 minus any prescribed positive error. -/
theorem asymptotic_lower (q : ℕ) (hq : 1 < q) (L : ℕ → ℕ) (hL : ∀ n, 0 < L n)
    (T : (n : ℕ) → Four (Fin (q^n)) → ℂ) (hT : ∀ n, MDS (T n))
    (b : (n : ℕ) → Fin (L n) → Branch (Fin (q^n))) (B : ℕ → ℝ) (F : ℝ)
    (hc : ∀ n u, ((b n u).cost : ℝ) ≤ (2:ℝ)^(B n))
    (hn : ∀ n u v, u ≠ v → 0 ≤ (ip (b n u).value (b n v).value).re)
    (hx : ∀ n, 0 < mass (total (b n))) (hf : 0 < F)
    (hF : ∀ n, F ≤ fidelity (T n) (total (b n)))
    (hsub : Tendsto (fun n => Real.logb 2 (L n) / n) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      3 - ε ≤ B n / ((n:ℝ) * Real.logb 2 q) := by sorry

/-- One branch attains squared fidelity one with product of edge dimensions
equal to the cube of the alphabet size. Its three edges form a star. -/
theorem star_attains {D : ℕ} (hD : 0 < D) {T : Four (Fin D) → ℂ} (hT : MDS T) :
    ∃ b : Fin 1 → Branch (Fin D),
      (∀ u, ((b u).cost : ℝ) = (2:ℝ)^(3 * Real.logb 2 D)) ∧
      (∀ u v, u ≠ v → 0 ≤ (ip (b u).value (b v).value).re) ∧
      0 < mass (total b) ∧ fidelity T (total b) = 1 := by sorry

end ThreeCuts
end
end
