module
public import PathFactors
@[expose] public section
noncomputable section
namespace MaximalRelevantVariables.Uniqueness
open Finset
open scoped Classical
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Node
variable {k t : ℕ}

structure NodeTrace (ι : Type) where
  indices : Finset ι
  W : (ι → ℤˣ) → ℤˣ
  lines : List ((ι → ℤˣ) → ℝ)

def treeValue (e : Idx k ↪ ι) (σ : Idx k → ℤˣ) (x : ι → ℤˣ) :=
  (tree k).eval (fun i => σ i * x (e i))

def prependLine (a b : ι) (s r : ℤˣ) (z : NodeTrace ι) : NodeTrace ι :=
  {z with lines := pathLine a b s r :: z.lines}

/-- Literal evaluation at the specified node, with its ordered signed factors. -/
def traceNode : {k : ℕ} → Node k → (Idx k ↪ ι) → (Idx k → ℤˣ) → NodeTrace ι
  | _+1,.root,e,σ => ⟨univ.map e,treeValue e σ,[]⟩
  | k+1,.underLeft w,e,σ => prependLine (e (top k 0)) (e (top k 1))
      (σ (top k 0)) (σ (top k 1)) (traceNode w ((upL k).trans e) (σ ∘ upL k))
  | k+1,.underRight w,e,σ => prependLine (e (top k 0)) (e (top k 1))
      (σ (top k 0)) (-σ (top k 1)) (traceNode w ((upR k).trans e) (σ ∘ upR k))

def traceQ (z : NodeTrace ι) (x : ι → ℤˣ) := (z.lines.map (fun g => g x)).prod

structure TraceSpec (T : (ι → ℤˣ) → ℤˣ) (D : Finset ι) (z : NodeTrace ι)
    (d t : ℕ) (H : (ι → ℤˣ) → ℝ) : Prop where
  inside : z.indices ⊆ D
  length : z.lines.length = t
  offH : DependsOn H (D \ z.indices)
  offQ : DependsOn (traceQ z) (D \ z.indices)
  expansion : ∀ x, toReal T x = H x + traceQ z x * toReal z.W x
  pureH : PureLevel H d
  pureQ : PureLevel (traceQ z) t
  flat : ∃ G : Finset (ι → ℤˣ), IsFlat G ∧ eqCount G = t ∧
    ∀ x, (traceQ z x)^2 = if x ∈ G then 1 else 0
  square : ∀ x, H x ^ 2 + traceQ z x ^ 2 = 1
  orthogonal : ∀ x, H x * traceQ z x = 0

lemma trace_root (T : (ι → ℤˣ) → ℤˣ) (D : Finset ι) (d : ℕ) :
    TraceSpec T D ⟨D,T,[]⟩ d 0 (fun _ => 0) := by
  refine ⟨Subset.rfl,rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,?_,?_,?_,?_,?_,?_⟩
  · simp [traceQ]
  · intro S _
    simp [fourier]
  · intro S h
    change fourier (fun _ : ι → ℤˣ => (1 : ℝ)) S = 0
    rw [fourier_one,ite_eq_right (fun he : S = ∅ => h (by rw [he,card_empty]))]
  · have hn : (univ : Finset (ι → ℤˣ)).Nonempty := univ_nonempty
    have hh := Subset.antisymm (subset_univ _) (subset_hull (univ : Finset (ι → ℤˣ)))
    refine ⟨univ,⟨hn,hh⟩,?_,by simp [traceQ]⟩
    have hc := card_hull_mul hn
    rw [hh,card_univ,Fintype.card_fun,Fintype.card_units_int] at hc
    have h := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2:ℕ)^Fintype.card ι)
      (hc.trans (mul_one _).symm)
    by_contra he
    have := one_lt_pow₀ (by decide : (1:ℕ)<2) he
    omega
  · simp [traceQ]
  · simp [traceQ]

lemma trace_step {T U V : (ι → ℤˣ) → ℤˣ} {D L R : Finset ι} {z : NodeTrace ι}
    {H : (ι → ℤˣ) → ℝ} {a b : ι} {s r : ℤˣ} (h : TraceSpec U L z (k+1) t H)
    (hv : PureLevel (toReal V) (k+1)) (hr : DependsOn (toReal V) R)
    (hd : Disjoint L R) (hl : L ⊆ D) (hrd : R ⊆ D)
    (ha : a ∈ D) (hb : b ∈ D) (hab : a ≠ b)
    (hal : a ∉ L) (hbl : b ∉ L) (har : a ∉ R) (hbr : b ∉ R)
    (ht : ∀ x, T x = if s*x a = r*x b then s*x a * U x else s*x a * V x) :
    ∃ H', TraceSpec T D (prependLine a b s r z) (k+2) (t+1) H' := by
  let H' := fun x => pathLine a b s r x * H x + pathLine a b s (-r) x * toReal V x
  have ha' : a ∉ L \ z.indices := fun he => hal (mem_sdiff.mp he).1
  have hb' : b ∉ L \ z.indices := fun he => hbl (mem_sdiff.mp he).1
  have aux (x y : ι → ℤˣ) (he : ∀ j ∈ D \ z.indices, x j = y j) :
      x a = y a ∧ x b = y b ∧ (∀ j ∈ L \ z.indices, x j = y j) ∧ toReal V x = toReal V y :=
    ⟨he a (mem_sdiff.mpr ⟨ha,fun m => hal (h.inside m)⟩),
     he b (mem_sdiff.mpr ⟨hb,fun m => hbl (h.inside m)⟩),
     fun j hj => he j (mem_sdiff.mpr ⟨hl (mem_sdiff.mp hj).1,(mem_sdiff.mp hj).2⟩),
     hr x y fun j hj => he j (mem_sdiff.mpr ⟨hrd hj,fun m => disjoint_left.mp hd (h.inside m) hj⟩)⟩
  have eq (x) : traceQ (prependLine a b s r z) x = pathLine a b s r x * traceQ z x := rfl
  refine ⟨H',h.inside.trans hl,by simp [prependLine,h.length],?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x y he
    obtain ⟨ea,eb,el,ev⟩ := aux x y he
    simp only [H',pathLine,ea,eb,h.offH x y el,ev]
  · intro x y he
    obtain ⟨ea,eb,el,_⟩ := aux x y he
    rw [eq,eq,h.offQ x y el]
    simp only [pathLine,ea,eb]
  · intro x
    rw [eq,show toReal T x = sgn (T x) from rfl,ht]
    simp only [H',line_value,neg_mul,← Int.units_ne_iff_eq_neg]
    split <;> rename_i hh
    · simp [hh,sgn_mul]
      rw [show sgn (U x) = _ from h.expansion x]
      simp only [prependLine]
      ring
    · simp [toReal,sgn_mul]
  · exact (pure_line h.pureH h.offH ha' hb' s r).add (pure_line hv hr har hbr s (-r))
  · exact pure_line h.pureQ h.offQ ha' hb' s r
  · obtain ⟨G,hg,hc,hs⟩ := h.flat
    exact extend_flat h.offQ ha' hab s r hg hc hs
  · intro x
    rw [eq]
    by_cases he : s*x a = r*x b <;>
      simp [H',line_value,neg_mul,← Int.units_ne_iff_eq_neg,he,mul_pow,sgn_sq,h.square,toReal_sq]
  · intro x
    rw [eq]
    by_cases he : s*x a = r*x b <;>
      simp [H',line_value,neg_mul,← Int.units_ne_iff_eq_neg,he]
    rcases mul_eq_zero.mp (h.orthogonal x) with h0|h0 <;> simp [h0]

lemma trace_child (e : Idx (k+1) ↪ ι) (σ : Idx (k+1) → ℤˣ)
    (l r : Idx k ↪ Idx (k+1)) (hdis : ∀ i j, l i ≠ r j)
    (hl : ∀ i j, top k j ≠ l i) (hr : ∀ i j, top k j ≠ r i)
    (q : ℤˣ) {z : NodeTrace ι} {H}
    (h : TraceSpec (treeValue (l.trans e) (σ ∘ l)) (univ.map (l.trans e)) z (k+1) t H)
    (he : ∀ x, treeValue e σ x =
      if σ (top k 0) * x (e (top k 0)) = q * x (e (top k 1)) then
        σ (top k 0) * x (e (top k 0)) * treeValue (l.trans e) (σ ∘ l) x
      else σ (top k 0) * x (e (top k 0)) * treeValue (r.trans e) (σ ∘ r) x) :
    ∃ H', TraceSpec (treeValue e σ) (univ.map e)
      (prependLine (e (top k 0)) (e (top k 1)) (σ (top k 0)) q z) (k+2) (t+1) H' := by
  have sub (p : Idx k ↪ Idx (k+1)) : univ.map (p.trans e) ⊆ univ.map e := by
    rw [← map_map]
    exact map_subset_map.mpr (subset_univ _)
  have fresh (p : Idx k ↪ Idx (k+1)) (hp : ∀ i j, top k j ≠ p i) (j) :
      e (top k j) ∉ univ.map (p.trans e) := by
    intro hm
    obtain ⟨i,_,hi⟩ := mem_map.mp hm
    exact hp i j (e.injective hi.symm)
  refine trace_step h (CanonicalOn.pure ⟨r.trans e,σ ∘ r,fun _ => rfl⟩ (by omega))
    ?_ ?_ (sub l) (sub r) (by simp) (by simp) (e.injective.ne (by intro h0; exact (by decide : (0 : Fin 2) ≠ 1) (Sum.inr.inj h0)))
    (fresh l hl _) (fresh l hl _) (fresh r hr _) (fresh r hr _) he
  · intro x y hxy
    apply congrArg sgn
    apply congrArg (tree k).eval
    exact funext fun i => congrArg _ (hxy _ (mem_map.mpr ⟨i,mem_univ _,rfl⟩))
  · refine disjoint_left.mpr fun a ha hb => ?_
    obtain ⟨i,_,rfl⟩ := mem_map.mp ha
    obtain ⟨j,_,hj⟩ := mem_map.mp hb
    exact hdis i j (e.injective hj.symm)

/-- Lemma 4D for a fixed signed embedding, without changing its orientation. -/
theorem fixed_node_decomposition (w : Node k) (e : Idx k ↪ ι) (σ : Idx k → ℤˣ) :
    ∃ H, TraceSpec (treeValue e σ) (univ.map e) (traceNode w e σ) (k+1) w.depth H := by
  induction w with
  | root => exact ⟨_,trace_root _ _ _⟩
  | @underLeft k w ih =>
    obtain ⟨H,h⟩ := ih ((upL k).trans e) (σ ∘ upL k)
    rw [show (Node.underLeft w).depth = w.depth + 1 by simp [depth,pathUp],traceNode]
    exact trace_child e σ (upL k) (upR k) (by
      intro i j he
      change (Sum.inl (Sum.inl i) : (Idx k ⊕ Idx k) ⊕ Fin 2) = Sum.inl (Sum.inr j) at he
      simp at he) (by
      intro i j he
      change (Sum.inr j : (Idx k ⊕ Idx k) ⊕ Fin 2) = Sum.inl (Sum.inl i) at he
      cases he)
      (by
      intro i j he
      change (Sum.inr j : (Idx k ⊕ Idx k) ⊕ Fin 2) = Sum.inl (Sum.inr i) at he
      cases he) _ h (fun _ => rfl)
  | @underRight k w ih =>
    obtain ⟨H,h⟩ := ih ((upR k).trans e) (σ ∘ upR k)
    rw [show (Node.underRight w).depth = w.depth + 1 by simp [depth,pathUp],traceNode]
    refine trace_child e σ (upR k) (upL k) (by
      intro i j he
      change (Sum.inl (Sum.inr i) : (Idx k ⊕ Idx k) ⊕ Fin 2) = Sum.inl (Sum.inl j) at he
      simp at he) (by
      intro i j he
      change (Sum.inr j : (Idx k ⊕ Idx k) ⊕ Fin 2) = Sum.inl (Sum.inr i) at he
      cases he)
      (by
      intro i j he
      change (Sum.inr j : (Idx k ⊕ Idx k) ⊕ Fin 2) = Sum.inl (Sum.inl i) at he
      cases he) _ h ?_
    intro x
    simp only [neg_mul,← Int.units_ne_iff_eq_neg,ite_not]
    rfl

end MaximalRelevantVariables.Uniqueness

