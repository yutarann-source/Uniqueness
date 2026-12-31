module
public import GlobalNode
@[expose] public section
noncomputable section
namespace MaximalRelevantVariables.Uniqueness
open Finset
open scoped Classical
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {D : Finset ι} {a b : ι} {d : ℕ} {p : (ι → ℤˣ) → ℝ}

lemma pure_fresh (h : PureLevel p d) (hp : DependsOn p D) (ha : a ∉ D) :
    PureLevel (fun x => p x * chi {a} x) (d+1) := by
  intro S hs
  rw [fourier_mul_chi]
  by_cases hm : a ∈ S
  · rw [MaximalRelevantVariables.symmDiff_singleton_of_mem hm]
    apply h
    rw [card_erase_of_mem hm]
    have := card_pos.mpr (show S.Nonempty from ⟨a,hm⟩)
    omega
  · rw [MaximalRelevantVariables.symmDiff_singleton_of_notMem hm]
    exact fourier_eq_zero_of_dependsOn hp fun he => ha (he (mem_insert_self _ _))

def pathLine (a b : ι) (s r : ℤˣ) (x : ι → ℤˣ) :=
  (sgn (s*x a) + sgn (r*x b)) / 2

lemma pure_line (h : PureLevel p d) (hp : DependsOn p D) (ha : a ∉ D) (hb : b ∉ D)
    (s r : ℤˣ) : PureLevel (fun x => pathLine a b s r x * p x) (d+1) := by
  have he : (fun x => pathLine a b s r x * p x) =
      fun x => sgn s / 2 * (p x * chi {a} x) + sgn r / 2 * (p x * chi {b} x) := by
    funext x
    simp only [pathLine,sgn_mul,chi_singleton]
    ring
  rw [he]
  exact ((pure_fresh h hp ha).scale _).add ((pure_fresh h hp hb).scale _)

lemma line_value (a b : ι) (s r : ℤˣ) (x : ι → ℤˣ) :
    pathLine a b s r x = if s*x a = r*x b then sgn (s*x a) else 0 := by
  unfold pathLine
  split
  next h => rw [h];ring
  next h => rw [sgn_eq_neg_of_ne h];ring

lemma extend_flat (hp : DependsOn p D) (ha : a ∉ D) (hab : a ≠ b)
    (s r : ℤˣ) {F : Finset (ι → ℤˣ)} (hf : IsFlat F) (hd : eqCount F = d)
    (hs : ∀ x, p x ^ 2 = if x ∈ F then 1 else 0) :
    ∃ G : Finset (ι → ℤˣ), IsFlat G ∧ eqCount G = d+1 ∧
      ∀ x, (pathLine a b s r x * p x)^2 = if x ∈ G then 1 else 0 := by
  let R := fun x : ι → ℤˣ => s*x a = r*x b
  let G := F.filter R
  have stays (x) (hx : x ∈ F) : flip a x ∈ F := by
    have he := hp (flip a x) x fun j hj => by
      have hn : j ≠ a := fun e => ha (e ▸ hj)
      simp [flip,hn]
    by_contra hn
    have hu := hs (flip a x)
    rw [he,hs,ite_eq_left hx,ite_eq_right hn] at hu
    norm_num at hu
  have toggles (x) : R (flip a x) ↔ ¬ R x := by
    simp only [R,flip,Function.update_self,Function.update_of_ne hab.symm,mul_neg,
      neg_eq_iff_eq_neg,← Int.units_ne_iff_eq_neg]
  have eq : G.card = (F.filter fun x => ¬ R x).card := by
    apply card_bij' (fun x _ => flip a x) (fun x _ => flip a x)
    · intro x hx
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨stays x hx,fun hn => (toggles x).mp hn he⟩
    · intro x hx
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨stays x hx,(toggles x).mpr he⟩
    · exact fun x _ => flip_flip _ x
    · exact fun x _ => flip_flip _ x
  have add := card_filter_add_card_filter_not (s := F) R
  rw [← eq,show F.filter R = G by rfl,← mul_two] at add
  have hn : G.Nonempty := card_pos.mp (by have := card_pos.mpr hf.1; omega)
  have he (x) : R x ↔ x a * x b = s * r := by
    unfold R
    rw [mul_comm s,mul_comm r,units_mul_eq_mul_iff]
  have hh : hull G = G := by
    refine Subset.antisymm ?_ (subset_hull _)
    intro z hz
    obtain ⟨x,hx⟩ := hn
    have aux (y) (hy : y ∈ G) := (he y).mp (mem_filter.mp hy).2
    have sub : G ⊆ F := filter_subset _ _
    refine mem_filter.mpr ⟨?_,(he z).mpr ((mem_hull.mp hz a b
      (fun u hu v hv => (aux u hu).trans (aux v hv).symm) x hx).trans (aux x hx))⟩
    rw [← hf.2]
    exact mem_hull.mpr fun i j h y hy =>
      (mem_hull.mp hz i j (fun u hu v hv => h u (sub hu) v (sub hv)) x hx).trans (h x (sub hx) y hy)
  refine ⟨G,⟨hn,hh⟩,?_,?_⟩
  · have h1 := card_hull_mul hn
    have h2 := card_hull_mul hf.1
    rw [hh,← h2,hf.2,hd,← add,mul_assoc,← pow_succ'] at h1
    have hm : StrictMono (fun r : ℕ => (2 : ℕ)^r) := by
      apply strictMono_nat_of_lt_succ
      intro r
      rw [pow_succ]
      have hr : 0 < (2 : ℕ)^r := by positivity
      omega
    exact hm.injective
      (Nat.eq_of_mul_eq_mul_left (card_pos.mpr hn) h1)
  · intro x
    rw [mul_pow,line_value,hs]
    by_cases h : s*x a = r*x b <;> simp [G,R,h,sgn_sq]

end MaximalRelevantVariables.Uniqueness

