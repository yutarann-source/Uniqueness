module
public import Solution
@[expose] public section
noncomputable section
namespace MaximalRelevantVariables.Uniqueness
open Finset
open scoped Classical
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {n k t : ℕ} {u v f : BooleanFunction n} {a b : Fin n}
open Node

def realizesTree (f : (ι → ℤˣ) → ℤˣ) (l : Idx k ↪ ι) (σ : Idx k → ℤˣ) :=
  ∀ x, f x = (tree k).eval (fun i => σ i * x (l i))

/-- Keep the actual child embeddings when grafting, including selector signs. -/
lemma graft_embedding {s : ℤˣ} (h : ForkAt f u v a b s)
    (l r : Idx k ↪ Fin n) (σ τ : Idx k → ℤˣ)
    (hl : realizesTree u l σ) (hr : realizesTree v r τ) :
    ∃ (e : Idx (k+1) ↪ Fin n) (δ : Idx (k+1) → ℤˣ),
      realizesTree f e δ ∧ (upL k).trans e = l ∧ (upR k).trans e = r ∧
      e (top k 0) = a ∧ e (top k 1) = b ∧ δ (top k 0) = 1 ∧ δ (top k 1) = s ∧
      (∀ i, δ (upL k i) = σ i) := by
  have hab := h.distinct
  have hdis := h.disjoint
  have ha := h.freshA
  have hb := h.freshB
  have hL (i) : l i ∈ relSet u := by rw [signed_support u l σ hl]; simp
  have hR (i) : r i ∈ relSet v := by rw [signed_support v r τ hr]; simp
  have hLR (i j) : l i ≠ r j := by
    intro he
    exact disjoint_left.mp hdis (hL i) (he.symm ▸ hR j)
  have fresh (z : Fin n) (hz : z ∉ relSet u ∪ relSet v) :
      (∀ i, l i ≠ z) ∧ (∀ j, r j ≠ z) :=
    ⟨fun i e => hz (mem_union_left _ (e ▸ hL i)), fun j e => hz (mem_union_right _ (e ▸ hR j))⟩
  obtain ⟨hla, hra⟩ := fresh a ha
  obtain ⟨hlb, hrb⟩ := fresh b hb
  let e : SwitchIdx (tree k).Index → Fin n :=
    Sum.elim (Sum.elim l r) (fun j => if j = 0 then a else b)
  have hinj : Function.Injective e := by
    rintro ((i | i) | i) ((j | j) | j)
    all_goals try fin_cases i
    all_goals try fin_cases j
    all_goals simp [e, hab, Ne.symm hab, hLR, fun i j => Ne.symm (hLR i j),
      hla, hra, hlb, hrb, fun i => Ne.symm (hla i), fun i => Ne.symm (hra i),
      fun i => Ne.symm (hlb i), fun i => Ne.symm (hrb i)]
  refine ⟨⟨e,hinj⟩,Sum.elim (Sum.elim σ τ) (fun j => if j = 0 then 1 else s),
    ?_,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩
  intro x
  rw [h.eval,hl x,hr x]
  change _ = switch (tree k).eval (fun i => Sum.elim (Sum.elim σ τ)
    (fun j : Fin 2 => if j = 0 then 1 else s) i * x (e i))
  simp [switch,e]

def markedTree (f : (ι → ℤˣ) → ℤˣ) (a b : ι) (X Y : Finset ι)
    (q : ℤˣ) (k t : ℕ) : Prop :=
  ∃ (e : Idx k ↪ ι) (δ : Idx k → ℤˣ) (w : Node k),
    realizesTree f e δ ∧ w.depth = t ∧ e (w.sel 0) = a ∧ e (w.sel 1) = b ∧
    δ (w.sel 0) * δ (w.sel 1) = q ∧ w.left.map e = X ∧ w.right.map e = Y

lemma marked_path {P : BooleanFunction n} (hp : TreePath P (k+2) t f)
    (hn : ForkAt P u v a b 1) (hu : Canonical u (k+1)) (hv : Canonical v (k+1)) :
    markedTree f a b (relSet u) (relSet v) 1 (k+1+t) t := by
  unfold Canonical at hu hv
  rw [Nat.add_sub_cancel] at hu hv
  induction hp with
  | here =>
    obtain ⟨l,σ,hl⟩ := hu
    obtain ⟨r,τ,hr⟩ := hv
    obtain ⟨e,δ,hf,el,er,ea,eb,da,db,_⟩ := graft_embedding hn l r σ τ hl hr
    refine ⟨e,δ,.root,hf,rfl,ea,eb,by rw [Node.sel,Node.sel,da,db,one_mul],?_,?_⟩
    · change (univ.map (upL k)).map e = _
      rw [map_map,el,signed_support u l σ hl]
    · change (univ.map (upR k)).map e = _
      rw [map_map,er,signed_support v r τ hr]
  | @step t T U V c d s h hs _ ih =>
    obtain ⟨l,σ,w,hl,hw,h0,h1,hq,hx,hy⟩ := ih
    unfold Canonical at hs
    rw [show k+2+t-1 = k+1+t by omega] at hs
    obtain ⟨r,τ,hr⟩ := hs
    obtain ⟨e,δ,hf,el,_,_,_,_,_,ds⟩ := graft_embedding h l r σ τ hl hr
    have ee (i) : e (upL _ i) = l i := congrArg (fun p : Idx (k+1+t) ↪ Fin n => p i) el
    refine ⟨e,δ,.underLeft w,hf,?_,?_,?_,?_,?_,?_⟩
    · simp [Node.depth,Node.pathUp,← hw]
    · rw [Node.sel,ee,h0]
    · rw [Node.sel,ee,h1]
    · rw [Node.sel,Node.sel,ds,ds,hq]
    · change (w.left.map (upL _)).map e = _
      rw [map_map,el,hx]
    · change (w.right.map (upL _)).map e = _
      rw [map_map,el,hy]

/-- Both physical orientations and any finite ambient type. The same signed
representation witnesses the selector, its depth and both exact child images. -/
theorem global_classification {d : ℕ} (F : (ι → ℤˣ) → ℤˣ) (hf : CanonicalOn F d)
    {A B : ι} (hab : A ≠ B) (q : ℤˣ) (hn : (onlyOn F A B q).Nonempty) :
    ∃ k t, d = k + 2 + t ∧
      markedTree F A B (onlyOn F A B q) (onlyOn F A B (-q)) q (k+1+t) t := by
  let e := Fintype.equivFin ι
  let p := e.toEmbedding
  let r : ι → ℤˣ := fun i => if i = A then q else 1
  have hr : r A * r B = q := by simp [r,hab.symm]
  have hs := only_input F p r A B 1
  have hm := only_input F p r A B (-1)
  rw [hr,mul_one] at hs
  rw [hr,mul_neg_one] at hm
  obtain ⟨k,t,hd,⟨w⟩⟩ := classification4C d _ (canon_input hf p r) (p.injective.ne hab)
    (by rw [hs]; exact hn.map)
  obtain ⟨l,σ,v,hl,hv,h0,h1,hq,hx,hy⟩ := marked_path w.path w.fork w.left w.right
  let bwd := e.symm.toEmbedding
  have back (i) : bwd (p i) = i := e.symm_apply_apply i
  have cancel (S : Finset ι) : (S.map p).map bwd = S := by
    rw [map_map,show p.trans bwd = Function.Embedding.refl ι by ext i;exact back i,map_refl]
  refine ⟨k,t,hd,l.trans bwd,fun i => σ i * r (bwd (l i)),v,?_,hv,?_,?_,?_,?_,?_⟩
  · intro x
    have h := hl (fun j => r (bwd j) * x (bwd j))
    have he : sEmb p r (fun j => r (bwd j) * x (bwd j)) = x := by
      funext i
      simp [sEmb,back,← mul_assoc,Int.units_mul_self]
    rw [signedInput,he] at h
    simpa only [Function.Embedding.trans_apply,mul_assoc] using h
  · exact (congrArg bwd h0).trans (back A)
  · exact (congrArg bwd h1).trans (back B)
  · dsimp only
    rw [h0,h1,back,back,mul_mul_mul_comm,hq,hr,one_mul]
  · rw [← map_map,hx,w.plus,hs,cancel]
  · rw [← map_map,hy,w.minus,hm,cancel]

end MaximalRelevantVariables.Uniqueness

