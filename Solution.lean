module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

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

theorem mass_nonneg (x : Ω → ℂ) : 0 ≤ mass x := by
  unfold mass
  positivity

theorem ip_sum (y : Ω → ℂ) (x : U → Ω → ℂ) :
    ip y (∑ u, x u) = ∑ u, ip y (x u) := by
  unfold ip
  rw [sum_comm (f := fun u w => conj (y w) * x u w)]
  apply sum_congr rfl
  intro w _
  rw [Finset.sum_apply, mul_sum]

/-- Each row, viewed as a vector, lies in a common subspace. -/
def Low (m : I → I → ℂ) (r : ℕ) : Prop :=
  ∃ S : Submodule ℂ (EuclideanSpace ℂ I), Module.finrank ℂ S ≤ r ∧
    ∀ i, WithLp.toLp 2 (m i) ∈ S

theorem low_factor {K : Type} [Fintype K] {m : I → I → ℂ}
    (a b : K → I → ℂ) (h : ∀ i j, m i j = ∑ k, a k i * b k j) :
    Low m (Fintype.card K) := by
  classical
  let v : K → EuclideanSpace ℂ I := fun k => WithLp.toLp 2 (b k)
  refine ⟨Submodule.span ℂ (Set.range v), ?_, fun i => ?_⟩
  · refine (finrank_span_le_card (R := ℂ) (Set.range v)).trans ?_
    rw [Set.toFinset_card]
    exact Fintype.card_range_le v
  · have he : WithLp.toLp 2 (m i) = ∑ k, a k i • v k := by
      apply WithLp.ofLp_injective
      ext j
      simp [WithLp.ofLp_sum, v, h, Finset.sum_apply]
    rw [he]
    exact Submodule.sum_mem _ (fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k)))

omit [Fintype U] in
theorem low_sum (s : Finset U) (m : U → I → I → ℂ) (r : U → ℕ)
    (h : ∀ u ∈ s, Low (m u) (r u)) :
    Low (∑ u ∈ s, m u) (∑ u ∈ s, r u) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⊥, ?_, fun i => ?_⟩ <;> simp
  | @insert u s hs ih =>
    obtain ⟨A, ha, hx⟩ := h u (by simp)
    obtain ⟨B, hb, hy⟩ := ih (fun v hv => h v (mem_insert_of_mem hv))
    rw [sum_insert hs, sum_insert hs]
    refine ⟨A ⊔ B, ?_, fun i => ?_⟩
    · have he := Submodule.finrank_sup_add_finrank_inf_eq A B
      omega
    · rw [Pi.add_apply, WithLp.toLp_add]
      exact Submodule.add_mem_sup (hx i) (hy i)

/-- Squared trace of a complex matrix is at most row rank times Frobenius mass. -/
theorem trace_bound {m : I → I → ℂ} {r : ℕ} (h : Low m r) :
    ‖∑ i, m i i‖ ^ 2 ≤ (r : ℝ) * (∑ i, ∑ j, ‖m i j‖ ^ 2) := by
  classical
  obtain ⟨S, hr, hs⟩ := h
  let X : I → S := fun i => ⟨WithLp.toLp 2 (m i), hs i⟩
  let b := stdOrthonormalBasis ℂ S
  let a : I × Fin (Module.finrank ℂ S) → ℂ := fun p => (b.repr (X p.1)) p.2
  let c : I × Fin (Module.finrank ℂ S) → ℂ := fun p => (b p.2).val p.1
  have hd : (∑ i, m i i) = ∑ p, a p * c p := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    have he := congrArg (fun z : S => z.val i) (b.sum_repr (X i))
    simpa [Submodule.coe_sum, WithLp.ofLp_sum, sum_apply, a, c, X] using he.symm
  have hc : (∑ p, ‖c p‖ ^ 2) = (Module.finrank ℂ S : ℝ) := by
    rw [Fintype.sum_prod_type, sum_comm]
    simp only [c, ← EuclideanSpace.norm_sq_eq]
    have hb (k) : ‖(b k).val‖ = 1 := b.norm_eq_one k
    simp [hb]
  have ha : (∑ p, ‖a p‖ ^ 2) = (∑ i, ∑ j, ‖m i j‖ ^ 2) := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    change (∑ j, ‖(b.repr (X i)) j‖ ^ 2) = _
    rw [← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map]
    exact EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (m i))
  rw [hd]
  calc
    _ ≤ (∑ p, ‖a p * c p‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ = (∑ p, ‖c p‖ * ‖a p‖) ^ 2 := by simp only [norm_mul, mul_comm]
    _ ≤ (∑ p, ‖c p‖ ^ 2) * (∑ p, ‖a p‖ ^ 2) :=
      sum_mul_sq_le_sq_mul_sq _ (fun p => ‖c p‖) (fun p => ‖a p‖)
    _ ≤ _ := by
      rw [hc, ha]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (by positivity)

section Chart
variable [DecidableEq I]

/-- After an indicated reindexing of the entries, the target is the identity matrix. -/
def diag (e : I × I ≃ Ω) (T : Ω → ℂ) : Prop :=
  ∀ i j, T (e (i,j)) = if i = j then 1 else 0

def flat (e : I × I ≃ Ω) (x : Ω → ℂ) (i j : I) : ℂ := x (e (i,j))

omit [DecidableEq I] in
theorem reindex (e : I × I ≃ Ω) (x : Ω → ℂ) :
    mass x = ∑ i, ∑ j, ‖flat e x i j‖ ^ 2 := by
  unfold mass
  rw [← e.sum_comp (fun w => ‖x w‖ ^ 2), Fintype.sum_prod_type]
  rfl

theorem diag_mass {e : I × I ≃ Ω} {T : Ω → ℂ} (h : diag e T) :
    mass T = Fintype.card I := by
  rw [reindex e]
  unfold diag at h
  simp [flat,h, apply_ite]

theorem bound {e : I × I ≃ Ω} {T x : Ω → ℂ} {r : ℕ}
    (ht : diag e T) (hx : Low (flat e x) r) :
    ‖ip T x‖ ^ 2 ≤ (r : ℝ) * mass x := by
  have he : ip T x = ∑ i, flat e x i i := by
    unfold ip
    rw [← e.sum_comp (fun w => conj (T w) * x w), Fintype.sum_prod_type]
    unfold diag at ht
    simp [flat,ht, apply_ite]
  rw [he, reindex e]
  exact trace_bound hx

omit [Fintype U] [Fintype Ω] [DecidableEq I] in
theorem flat_low_sum {e : I × I ≃ Ω} (s : Finset U)
    (x : U → Ω → ℂ) (r : U → ℕ)
    (h : ∀ u ∈ s, Low (flat e (x u)) (r u)) :
    Low (flat e (∑ u ∈ s, x u)) (∑ u ∈ s, r u) := by
  have hh : flat e (∑ u ∈ s, x u) = ∑ u ∈ s, flat e (x u) := by
    funext i j
    unfold flat
    rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
  rw [hh]
  exact low_sum s _ r h

end Chart

/-- Coherent sum of all vectors assigned to one index. Empty groups contribute zero. -/
def group {J : Type} [DecidableEq J] (g : U → J) (x : U → Ω → ℂ)
    (j : J) : Ω → ℂ := ∑ u with g u = j, x u

theorem grouped {J : Type} [Fintype J] [DecidableEq J] [DecidableEq I]
    (g : U → J) (x : U → Ω → ℂ) (r : U → ℕ)
    (e : J → I × I ≃ Ω) {T : Ω → ℂ}
    (ht : ∀ j, diag (e j) T) (hx : ∀ u, Low (flat (e (g u)) (x u)) (r u)) :
    ‖ip T (∑ u, x u)‖ ^ 2 ≤ ((∑ u, r u : ℕ) : ℝ) * ∑ j, mass (group g x j) := by
  have hr : ∀ j, Low (flat (e j) (group g x j)) (∑ u with g u = j, r u) := by
    intro j
    apply flat_low_sum
    intro u hu
    rw [← (mem_filter.mp hu).2]
    exact hx u
  have he : (∑ u, x u) = ∑ j, group g x j := (sum_fiberwise univ g x).symm
  rw [he, ip_sum]
  calc
    _ ≤ (∑ j, ‖ip T (group g x j)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ (∑ j, ((∑ u with g u = j, r u : ℕ) : ℝ)) * ∑ j, mass (group g x j) :=
      sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => Nat.cast_nonneg _)
        (fun _ _ => mass_nonneg _) (fun j _ => bound (ht j) (hr j))
    _ = _ := by rw [← Nat.cast_sum, sum_fiberwise]

theorem mass_eq (x : Ω → ℂ) : mass x = (ip x x).re := by
  unfold mass ip
  rw [Complex.re_sum]
  apply sum_congr rfl
  intro w _
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem mass_sum (x : U → Ω → ℂ) :
    mass (∑ u, x u) = ∑ u, ∑ v, (ip (x u) (x v)).re := by
  rw [mass_eq]
  have he (w : Ω → ℂ) : ip (∑ u, x u) w = ∑ u, ip (x u) w := by
    unfold ip
    rw [sum_comm (f := fun u a => conj (x u a) * w a)]
    apply sum_congr rfl
    intro a _
    rw [Finset.sum_apply, map_sum, Finset.sum_mul]
  rw [he, Complex.re_sum]
  simp_rw [ip_sum, Complex.re_sum]

theorem mass_dom (x : U → Ω → ℂ) (h : ∀ u v, u ≠ v → 0 ≤ (ip (x u) (x v)).re) :
    (∑ u, mass (x u)) ≤ mass (∑ u, x u) := by
  classical
  rw [mass_sum]
  apply sum_le_sum
  intro u _
  rw [mass_eq]
  refine single_le_sum (f := fun v => (ip (x u) (x v)).re) ?_ (mem_univ u)
  intro v _
  by_cases hv : u = v
  · subst v
    rw [← mass_eq]
    exact mass_nonneg _
  exact h _ _ hv

omit [Fintype Ω] in
/-- Splitting a network into the labels on the crossing edges and the
two (independent) internal edge labels produces a low rank flattening. -/
theorem wire {K A B E : Type} [Fintype K] [Fintype A] [Fintype B] [Fintype E]
    (e : I × I ≃ Ω) (f : E → Ω → ℂ) (σ : K × A × B ≃ E)
    (a : K → A → I → ℂ) (b : K → B → I → ℂ)
    (h : ∀ k l r i j, f (σ (k,l,r)) (e (i,j)) = a k l i * b k r j) :
    Low (flat e (fun w => ∑ v, f v w)) (Fintype.card K) := by
  apply low_factor (fun k i => ∑ l, a k l i) (fun k j => ∑ r, b k r j)
  intro i j
  unfold flat
  change (∑ v, f v (e (i,j))) = _
  rw [← σ.sum_comp (fun v => f v (e (i,j))), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro k _
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  simp only [h]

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

theorem low [Fintype A] (b : Branch A) (P : Cut → Equiv.Perm (A × A)) (j : Cut) :
    Low (flat (chart P j) b.value) (b.cap j) := by
  cases j with
  | ab =>
    let σ : (b.Bx × b.Cx) × Fin b.a × Fin b.b ≃ b.W :=
      ⟨fun w => (w.2,w.1), fun w => (w.2,w.1), fun _ => rfl, fun _ => rfl⟩
    have h := wire (chart P .ab) b.mon σ
      (fun k i x => b.f₁ i k.1.1 k.2.1 x.1 * b.f₂ i k.1.2 k.2.2 x.2)
      (fun k i x => b.f₃ i k.1.1 k.2.2 (P .ab x).1 * b.f₄ i k.1.2 k.2.1 (P .ab x).2)
      (by intros; simp [mon,σ,chart]; ring)
    simpa only [Bx,Cx,Fintype.card_prod,Fintype.card_fin,cap] using! h
  | ac =>
    let σ : (b.Ax × b.Cx) × Fin b.c × Fin b.d ≃ b.W :=
      ⟨fun w => (w.1.1,w.2,w.1.2), fun w => ((w.1,w.2.2),w.2.1),
        fun _ => rfl, fun _ => rfl⟩
    have h := wire (chart P .ac) b.mon σ
      (fun k i x => b.f₁ k.1.1 i k.2.1 x.1 * b.f₃ k.1.2 i k.2.2 x.2)
      (fun k i x => b.f₂ k.1.1 i k.2.2 (P .ac x).1 * b.f₄ k.1.2 i k.2.1 (P .ac x).2)
      (by intros; simp [mon,σ,chart]; ring)
    simpa only [Ax,Cx,Fintype.card_prod,Fintype.card_fin,cap] using! h
  | ad =>
    let σ : (b.Ax × b.Bx) × Fin b.p × Fin b.q ≃ b.W :=
      ⟨fun w => (w.1.1,w.1.2,w.2), fun w => ((w.1,w.2.1),w.2.2),
        fun _ => rfl, fun _ => rfl⟩
    have h := wire (chart P .ad) b.mon σ
      (fun k i x => b.f₁ k.1.1 k.2.1 i x.1 * b.f₄ k.1.2 k.2.2 i x.2)
      (fun k i x => b.f₂ k.1.1 k.2.2 i (P .ad x).1 * b.f₃ k.1.2 k.2.1 i (P .ad x).2)
      (by intros; simp [mon,σ,chart]; ring)
    simpa only [Ax,Bx,Fintype.card_prod,Fintype.card_fin,cap] using! h

/-- A cut of minimum capacity. Ties go to ab, then ac, then ad. -/
def best (b : Branch A) : Cut :=
  if b.cap .ab ≤ b.cap .ac then
    if b.cap .ab ≤ b.cap .ad then .ab else .ad
  else if b.cap .ac ≤ b.cap .ad then .ac else .ad

theorem best_le (b : Branch A) (j : Cut) : b.cap b.best ≤ b.cap j := by
  cases j <;> unfold best <;> split_ifs <;> omega

theorem cube (b : Branch A) : (b.cap b.best)^3 ≤ b.cost^2 := by
  calc
    _ = b.cap b.best * b.cap b.best * b.cap b.best := by ring
    _ ≤ b.cap .ab * b.cap .ac * b.cap .ad :=
      Nat.mul_le_mul (Nat.mul_le_mul (b.best_le _) (b.best_le _)) (b.best_le _)
    _ = _ := by simp only [cap,cost]; ring

theorem best_budget (b : Branch A) (B : ℝ) (hb : (b.cost : ℝ) ≤ (2:ℝ)^B) :
    (b.cap b.best : ℝ) ≤ (2:ℝ)^(2*B/3) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show 3 ≠ 0 by decide)).mp
  calc
    _ ≤ (b.cost : ℝ)^2 := by exact_mod_cast b.cube
    _ ≤ ((2:ℝ)^B)^2 := pow_le_pow_left₀ (by positivity) hb _
    _ = _ := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
          ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
      congr 1
      push_cast
      ring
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

theorem mass_target {T : Four A → ℂ} (hT : MDS T) :
    mass T = (Fintype.card A : ℝ)^2 := by
  obtain ⟨P,h⟩ := hT
  rw [diag_mass (h .ab),Fintype.card_prod,sq,Nat.cast_mul]

theorem grouped_cap {T : Four A → ℂ} (hT : MDS T) (b : U → Branch A) :
    ‖ip T (total b)‖ ^ 2 ≤ (∑ u, ((b u).cap (b u).best : ℝ)) * ∑ j, mass (Z b j) := by
  obtain ⟨P,h⟩ := hT
  rw [← Nat.cast_sum]
  exact grouped (fun u => (b u).best) (fun u => (b u).value)
    (fun u => (b u).cap (b u).best) (chart P) h (fun u => (b u).low P _)

theorem grouped_budget {T : Four A → ℂ} (hT : MDS T) (b : U → Branch A)
    (B : ℝ) (hc : ∀ u, ((b u).cost : ℝ) ≤ (2:ℝ)^B) :
    ‖ip T (total b)‖ ^ 2 ≤
      (Fintype.card U : ℝ) * (2:ℝ)^(2*B/3) * ∑ j, mass (Z b j) := by
  apply (grouped_cap hT b).trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun _ _ => mass_nonneg _))
  have hh := Finset.sum_le_card_nsmul univ _ ((2:ℝ)^(2*B/3))
    (fun u _ => (b u).best_budget B (hc u))
  simpa only [card_univ,nsmul_eq_mul] using hh

/-- Squared fidelity is bounded by the branch count times the common
capacity bound times the total squared norms of the three sums, divided by
the squared norms of the output and target. -/
theorem grouped_fidelity {T : Four A → ℂ} (hT : MDS T) (b : U → Branch A)
    (B : ℝ) (hc : ∀ u, ((b u).cost : ℝ) ≤ (2:ℝ)^B) :
    fidelity T (total b) ≤
      (Fintype.card U : ℝ) * (2:ℝ)^(2*B/3) * (∑ j, mass (Z b j)) /
        (mass (total b) * (Fintype.card A : ℝ)^2) := by
  unfold fidelity
  rw [mass_target hT]
  exact div_le_div_of_nonneg_right (grouped_budget hT b B hc)
    (mul_nonneg (mass_nonneg _) (sq_nonneg _))

/-- Sum of branch Frobenius norms divided by the norm of the coherent sum. -/
def kappa (b : U → Branch A) : ℝ :=
  (∑ u, Real.sqrt (mass (b u).value)) / Real.sqrt (mass (total b))

omit [Fintype U] in
theorem branch_budget {T : Four A → ℂ} (hT : MDS T) (b : U → Branch A)
    (B : ℝ) (hc : ∀ u, ((b u).cost : ℝ) ≤ (2:ℝ)^B) :
    ∀ u, ‖ip T (b u).value‖^2 ≤ (2:ℝ)^(2*B/3) * mass (b u).value := by
  obtain ⟨P,h⟩ := hT
  intro u
  exact (bound (h _) ((b u).low P (b u).best)).trans
    (mul_le_mul_of_nonneg_right ((b u).best_budget B (hc u)) (mass_nonneg _))

/-- The alternative bound uses the squared ratio of the sum of branch
norms to the output norm. There is no extra factor for the branch count. -/
theorem kappa_fidelity {T : Four A → ℂ} (hT : MDS T) (b : U → Branch A)
    (B : ℝ) (hc : ∀ u, ((b u).cost : ℝ) ≤ (2:ℝ)^B) :
    fidelity T (total b) ≤ (kappa b)^2 * (2:ℝ)^(2*B/3) / (Fintype.card A : ℝ)^2 := by
  let R := (2:ℝ)^(2*B/3)
  have hr : 0 ≤ R := by unfold R; positivity
  have h : ‖ip T (total b)‖^2 ≤ R * (∑ u, Real.sqrt (mass (b u).value))^2 := by
    unfold total
    rw [ip_sum]
    calc
      _ ≤ (∑ u, ‖ip T (b u).value‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
      _ ≤ (∑ u, Real.sqrt R * Real.sqrt (mass (b u).value))^2 := by
        apply pow_le_pow_left₀ (by positivity) _ _
        apply sum_le_sum
        intro u _
        rw [← Real.sqrt_mul hr]
        exact Real.le_sqrt_of_sq_le (branch_budget hT b B hc u)
      _ = _ := by rw [← mul_sum, mul_pow, Real.sq_sqrt hr]
  unfold fidelity kappa
  rw [mass_target hT, div_pow, Real.sq_sqrt (mass_nonneg _)]
  apply (div_le_div_of_nonneg_right h (mul_nonneg (mass_nonneg _) (sq_nonneg _))).trans
  rw [div_mul_eq_div_div, div_mul_eq_mul_div, mul_comm R]

theorem nonnegative_fidelity {T : Four A → ℂ} (hT : MDS T) (b : U → Branch A)
    (B : ℝ) (hc : ∀ u, ((b u).cost : ℝ) ≤ (2:ℝ)^B)
    (hn : ∀ u v, u ≠ v → 0 ≤ (ip (b u).value (b v).value).re)
    (hx : 0 < mass (total b)) :
    fidelity T (total b) ≤
      (Fintype.card U : ℝ) * (2:ℝ)^(2*B/3) / (Fintype.card A : ℝ)^2 := by
  have h : ‖ip T (total b)‖^2 ≤
      (Fintype.card U : ℝ) * (2:ℝ)^(2*B/3) * mass (total b) := by
    unfold total
    rw [ip_sum]
    calc
      _ ≤ (∑ u, ‖ip T (b u).value‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
      _ ≤ (∑ _u : U, (2:ℝ)^(2*B/3)) * ∑ u, mass (b u).value :=
        sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => by positivity)
          (fun _ _ => mass_nonneg _) (fun u _ => branch_budget hT b B hc u)
      _ ≤ _ := by
        rw [sum_const, card_univ,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_left (mass_dom (fun u => (b u).value) hn) (by positivity)
  unfold fidelity
  rw [mass_target hT, div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ hx).mpr h) (sq_nonneg _)

/-- A nonnegative sum of real cross terms between different groups
suffices to drop the factor measuring cancellation. -/
theorem group_nonnegative_fidelity {T : Four A → ℂ} (hT : MDS T) (b : U → Branch A)
    (B : ℝ) (hc : ∀ u, ((b u).cost : ℝ) ≤ (2:ℝ)^B)
    (hn : 0 ≤ ∑ j, ∑ k with j ≠ k, (ip (Z b j) (Z b k)).re)
    (hx : 0 < mass (total b)) :
    fidelity T (total b) ≤
      (Fintype.card U : ℝ) * (2:ℝ)^(2*B/3) / (Fintype.card A : ℝ)^2 := by
  have h : (∑ j, mass (Z b j)) ≤ mass (total b) := by
    have he : total b = ∑ j, Z b j :=
      (sum_fiberwise univ (fun u => (b u).best) (fun u => (b u).value)).symm
    rw [he, mass_sum]
    apply (le_add_of_nonneg_right hn).trans
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro j _
    rw [mass_eq, ← sum_filter_add_sum_filter_not (s := univ)
        (p := fun k => j = k) (f := fun k => (ip (Z b j) (Z b k)).re)]
    simp [Finset.sum_filter,Ne]
  unfold fidelity
  rw [mass_target hT, div_mul_eq_div_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact (div_le_iff₀ hx).mpr ((grouped_budget hT b B hc).trans
    (mul_le_mul_of_nonneg_left h (by positivity)))

/-- A dimension-D star realizes any target on (Fin D)^4. -/
def starNet {D : ℕ} (T : Four (Fin D) → ℂ) : Branch (Fin D) where
  a := D
  b := 1
  c := D
  d := 1
  p := D
  q := 1
  f₁ := fun i j k x => T ((x,i),j,k)
  f₂ := fun i _ _ x => if i = x then 1 else 0
  f₃ := fun _ j _ x => if j = x then 1 else 0
  f₄ := fun _ _ k x => if k = x then 1 else 0

theorem star_cost {D : ℕ} (T : Four (Fin D) → ℂ) :
    (starNet T).cost = D^3 := by
  simp [Branch.cost,starNet]
  ring

theorem star_value {D : ℕ} (T : Four (Fin D) → ℂ) : (starNet T).value = T := by
  funext x
  change (∑ w : (Fin D × Fin 1) × (Fin D × Fin 1) × (Fin D × Fin 1),
    (starNet T).mon w x) = T x
  rw [Finset.sum_eq_single ((x.1.2,0),(x.2.1,0),(x.2.2,0))]
  · simp [Branch.mon,starNet]
  · rintro ⟨⟨i,i'⟩,⟨j,j'⟩,k,k'⟩ _ hne
    have h1 : i' = 0 := Subsingleton.elim _ _
    have h2 : j' = 0 := Subsingleton.elim _ _
    have h3 : k' = 0 := Subsingleton.elim _ _
    simp [Branch.mon,starNet, mul_ite]
    intro hk hj hi
    exact False.elim (hne (by simp [h1,h2,h3,hk,hj,hi]))
  · simp

theorem cost_lower [Nonempty A] [Nonempty U] {T : Four A → ℂ} (hT : MDS T)
    (b : U → Branch A) (B F : ℝ) (hc : ∀ u, ((b u).cost : ℝ) ≤ (2:ℝ)^B)
    (hn : ∀ u v, u ≠ v → 0 ≤ (ip (b u).value (b v).value).re)
    (hx : 0 < mass (total b)) (hf : 0 < F) (hF : F ≤ fidelity T (total b)) :
    3 * Real.logb 2 (Fintype.card A) ≤
      B + (3/2 : ℝ) * (Real.logb 2 (Fintype.card U) - Real.logb 2 F) := by
  have h := hF.trans (nonnegative_fidelity hT b B hc hn hx)
  have hd : 0 < (Fintype.card A : ℝ) := by positivity
  have hl : 0 < (Fintype.card U : ℝ) := by positivity
  have hk := (le_div_iff₀ (sq_pos_of_pos hd)).mp h
  have ht := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (mul_pos hf (sq_pos_of_pos hd)) hk
  rw [Real.logb_mul hf.ne' (by positivity), Real.logb_pow,
      Real.logb_mul hl.ne' (by positivity), Real.logb_rpow (by norm_num) (by norm_num)] at ht
  push_cast at ht
  linarith

open Filter Topology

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
      3 - ε ≤ B n / ((n:ℝ) * Real.logb 2 q) := by
  intro ε he
  have hq' : (1:ℝ) < q := by exact_mod_cast hq
  have hp := Real.logb_pos (by norm_num : (1:ℝ) < 2) hq'
  have ht : Tendsto (fun n : ℕ => Real.logb 2 F / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  have hd := (hsub.sub ht)
  rw [sub_zero] at hd
  have hs : 0 < (2/3:ℝ) * ε * Real.logb 2 q := by positivity
  filter_upwards [hd.eventually (gt_mem_nhds hs), eventually_gt_atTop 0] with n hn' hn0
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn0
  change Real.logb 2 (L n) / (n:ℝ) - Real.logb 2 F / (n:ℝ) < _ at hn'
  rw [← sub_div, div_lt_iff₀ hnr] at hn'
  let : Nonempty (Fin (L n)) := ⟨⟨0,hL n⟩⟩
  let : Nonempty (Fin (q^n)) := ⟨⟨0,pow_pos (show 0 < q by omega) n⟩⟩
  have h := cost_lower (hT n) (b n) (B n) F (hc n) (hn n) (hx n) hf (hF n)
  rw [Fintype.card_fin,Fintype.card_fin, Nat.cast_pow,Real.logb_pow] at h
  rw [le_div_iff₀ (mul_pos hnr hp)]
  linarith

omit [DecidableEq A] in
theorem fidelity_self {T : Four A → ℂ} (hp : 0 < mass T) : fidelity T T = 1 := by
  have he : ip T T = (mass T : ℂ) := by
    unfold ip mass
    rw [Complex.ofReal_sum]
    apply sum_congr rfl
    intro w _
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  unfold fidelity
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, sq, div_self]
  exact (mul_pos hp hp).ne'

/-- One branch attains squared fidelity one with product of edge dimensions
equal to the cube of the alphabet size. Its three edges form a star. -/
theorem star_attains {D : ℕ} (hD : 0 < D) {T : Four (Fin D) → ℂ} (hT : MDS T) :
    ∃ b : Fin 1 → Branch (Fin D),
      (∀ u, ((b u).cost : ℝ) = (2:ℝ)^(3 * Real.logb 2 D)) ∧
      (∀ u v, u ≠ v → 0 ≤ (ip (b u).value (b v).value).re) ∧
      0 < mass (total b) ∧ fidelity T (total b) = 1 := by
  let b : Fin 1 → Branch (Fin D) := fun _ => starNet T
  have he : total b = T := by simp [total,b,star_value]
  have hp : 0 < mass T := by
    rw [mass_target hT,Fintype.card_fin]
    positivity
  refine ⟨b, fun u => ?_,fun u v huv => False.elim (huv (Subsingleton.elim _ _)), ?_, ?_⟩
  · change ((starNet T).cost : ℝ) = _
    rw [star_cost, Nat.cast_pow, mul_comm (3:ℝ), ← Nat.cast_ofNat (R := ℝ) (n := 3),
        Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
  · rw [he]; exact hp
  · rw [he]; exact fidelity_self hp

theorem card_cut : Fintype.card Cut = 3 := by decide

omit [DecidableEq A] in
theorem stable_sum (z : Cut → Four A → ℂ) (δ : ℝ)
    (h : ∀ i j, i ≠ j →
      -(1-δ)*(mass (z i)+mass (z j)) ≤ 4*(ip (z i) (z j)).re) :
    δ * (∑ i, mass (z i)) ≤ mass (∑ i, z i) := by
  have he (i j : Cut) :
      (if i = j then (6-2*δ)*mass (z i) else 0) -
      (1-δ)*(mass (z i)+mass (z j)) ≤ 4*(ip (z i) (z j)).re := by
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl, ← mass_eq]
      exact le_of_eq (by ring)
    rw [ite_eq_right hij,zero_sub,← neg_mul]
    exact h i j hij
  have hh := Finset.sum_le_sum (s:=univ) (fun i _ =>
    Finset.sum_le_sum (s:=univ) (fun j _ => he i j))
  simp only [sum_sub_distrib, ← Finset.mul_sum, sum_add_distrib, sum_const,
    sum_ite_eq, mem_univ, ite_true, card_univ, card_cut, nsmul_eq_mul] at hh
  push_cast at hh
  rw [mass_sum]
  linarith

omit [DecidableEq A] in
theorem mass_zero {x : Four A → ℂ} (h : mass x ≤ 0) : x = 0 := by
  funext i
  have hi : ‖x i‖^2 ≤ 0 :=
    (single_le_sum (f := fun j => ‖x j‖^2) (fun j _ => sq_nonneg _) (mem_univ i)).trans h
  change x i = 0
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (x i)])

/-- A saving beyond the threshold set by δ forces two distinct nonzero
groups with real normalized inner product strictly below −(1−δ)/2. -/
theorem forced_pair {T : Four A → ℂ} (hT : MDS T) (b : U → Branch A)
    (B δ : ℝ) (hc : ∀ u, ((b u).cost : ℝ) ≤ (2:ℝ)^B)
    (hx : 0 < mass (total b)) (hd : 0 < δ) (hd' : δ ≤ 1)
    (gap : (Fintype.card U : ℝ) * (2:ℝ)^(2*B/3) <
      δ * (Fintype.card A : ℝ)^2 * fidelity T (total b)) :
    ∃ i j, i ≠ j ∧ 0 < mass (Z b i) ∧ 0 < mass (Z b j) ∧
      2 * (ip (Z b i) (Z b j)).re <
        -(1-δ) * Real.sqrt (mass (Z b i)) * Real.sqrt (mass (Z b j)) := by
  have hw : ∃ i j, i ≠ j ∧
      4 * (ip (Z b i) (Z b j)).re <
        -(1-δ) * (mass (Z b i) + mass (Z b j)) := by
    by_contra! h
    have hs := stable_sum (Z b) δ h
    have he : total b = ∑ j, Z b j :=
      (sum_fiberwise univ (fun u => (b u).best) (fun u => (b u).value)).symm
    rw [← he] at hs
    apply (not_le_of_gt gap)
    have hf := grouped_fidelity hT b B hc
    have hr := mul_le_mul_of_nonneg_left hf (mul_nonneg hd.le (sq_nonneg (Fintype.card A : ℝ)))
    apply hr.trans
    by_cases hA : (Fintype.card A : ℝ) = 0
    · rw [hA]
      simp
      positivity
    rw [← mul_div_assoc, div_le_iff₀ (mul_pos hx (sq_pos_of_ne_zero hA))]
    calc
      _ = ((Fintype.card U : ℝ) * (2:ℝ)^(2*B/3)) * (Fintype.card A : ℝ)^2 *
        (δ * ∑ j, mass (Z b j)) := by ring
      _ ≤ _ := by
        apply (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤
          ((Fintype.card U : ℝ) * (2:ℝ)^(2*B/3)) * (Fintype.card A : ℝ)^2)).trans
        exact le_of_eq (by ring)
  obtain ⟨i,j,hij,hi⟩ := hw
  have hn : 4 * (ip (Z b i) (Z b j)).re < 0 :=
    hi.trans_le (mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (add_nonneg (mass_nonneg _) (mass_nonneg _)))
  refine ⟨i,j,hij,?_,?_,?_⟩
  · by_contra! hn'
    rw [mass_zero hn'] at hn
    simp [ip] at hn
  · by_contra! hn'
    rw [mass_zero hn'] at hn
    simp [ip] at hn
  · have ha : 2 * Real.sqrt (mass (Z b i)) * Real.sqrt (mass (Z b j)) ≤
        mass (Z b i) + mass (Z b j) := by
      nlinarith [sq_nonneg (Real.sqrt (mass (Z b i)) - Real.sqrt (mass (Z b j))),
        Real.sq_sqrt (mass_nonneg (Z b i)), Real.sq_sqrt (mass_nonneg (Z b j))]
    linarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hd')]

/-- Take n tensor copies and group the symbols by party using a common alphabet bijection. -/
def copies {n : ℕ} {W : Type} (T : Four A → ℂ) (f : W ≃ (Fin n → A)) (x : Four W) : ℂ :=
  ∏ k, T ((f x.1.1 k, f x.1.2 k),f x.2.1 k,f x.2.2 k)

omit [Fintype A] in
/-- Taking grouped tensor powers preserves the three permutation flattenings. -/
theorem copies_mds {n : ℕ} {W : Type} [DecidableEq W] {T : Four A → ℂ}
    (hT : MDS T) (f : W ≃ (Fin n → A)) : MDS (copies T f) := by
  obtain ⟨P,h⟩ := hT
  let e : W × W ≃ (Fin n → A × A) := (Equiv.prodCongr f f).trans
    (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => A) (fun _ => A)).symm
  let π (j : Cut) : Equiv.Perm (W × W) :=
    (e.trans (Equiv.arrowCongr (Equiv.refl (Fin n)) (P j))).trans e.symm
  refine ⟨π, fun j x y => ?_⟩
  have hπ (k : Fin n) : e (π j y) k = P j (e y k) := by
    change e (e.symm (fun t => P j (e y t))) k = _
    rw [Equiv.apply_symm_apply]
  have hc (k : Fin n) :
      let z := chart π j (x,y)
      ((f z.1.1 k,f z.1.2 k),f z.2.1 k,f z.2.2 k) =
        chart P j (e x k, e y k) := by
    have hp := hπ k
    change (f (π j y).1 k, f (π j y).2 k) = P j (e y k) at hp
    have hl := congrArg Prod.fst hp
    have hr := congrArg Prod.snd hp
    change f (π j y).1 k = (P j (e y k)).1 at hl
    change f (π j y).2 k = (P j (e y k)).2 at hr
    cases j <;> simp only [chart, Equiv.trans_apply, Equiv.prodCongr_apply,
      Equiv.refl_apply, Equiv.coe_fn_mk, Prod.map, hl,hr] <;> rfl
  unfold copies
  have hh (k : Fin n) :
      T ((f (chart π j (x,y)).1.1 k,f (chart π j (x,y)).1.2 k),
        f (chart π j (x,y)).2.1 k,f (chart π j (x,y)).2.2 k) =
      if e x k = e y k then 1 else 0 := by
    rw [show ((f (chart π j (x,y)).1.1 k,f (chart π j (x,y)).1.2 k),
        f (chart π j (x,y)).2.1 k,f (chart π j (x,y)).2.2 k) = _ from hc k]
    exact h j _ _
  simp_rw [hh]
  rw [Finset.prod_boole]
  simp [← funext_iff, e.injective.eq_iff]

end ThreeCuts
end
end
