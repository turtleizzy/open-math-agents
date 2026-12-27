import Dec27IDTower

/-! A rational point on a periodic invariant set becomes fixed modulo
one after passing to a subsemigroup and taking a forward image. -/

namespace ThreeCubesResearch.ID
open Set

def Fix (s a : ℝ) : Prop := ∃ z : ℤ, s*a=a+z

structure Anchor (p q : ℕ) (E : Set ℝ) (k : ℕ) (a : ℝ) : Prop where
  mem : a ∈ E
  torsion : Torsion a
  pos : 0<k
  left : Fix ((p:ℝ)^k) a
  right : Fix ((q:ℝ)^k) a

variable {p q : ℕ} {E : Set ℝ}

private theorem fixed_powers {d : ℕ} (hd : 0<d) (p q : ℕ) :
    ∃ i k : ℕ, 0<k ∧ p^(i+k) ≡ p^i [MOD d] ∧ q^(i+k) ≡ q^i [MOD d] := by
  let f : Fin (d*d+1) → Fin d × Fin d := fun i =>
    (⟨p^i.val%d,Nat.mod_lt _ hd⟩,⟨q^i.val%d,Nat.mod_lt _ hd⟩)
  obtain ⟨i,j,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have aux (u v : Fin (d*d+1)) (hu : u<v) (huv : f v=f u) :
      ∃ i k : ℕ, 0<k ∧ p^(i+k) ≡ p^i [MOD d] ∧ q^(i+k) ≡ q^i [MOD d] := by
    have h : u.val<v.val := hu
    refine ⟨u.val,v.val-u.val,Nat.sub_pos_of_lt h,?_⟩
    rw [Nat.add_sub_of_le h.le]
    exact ⟨congrArg (fun z : Fin d × Fin d => z.1.val) huv,congrArg (fun z : Fin d × Fin d => z.2.val) huv⟩
  exact (lt_or_gt_of_ne hne).elim (fun h => aux i j h he.symm) (fun h => aux j i h he)

private theorem fixes {d i k : ℕ} {x : ℝ} {z : ℤ}
    (hx : (d:ℝ)*x=z) (h : p^(i+k) ≡ p^i [MOD d]) :
    Fix ((p:ℝ)^k) ((p:ℝ)^i*q^i*x) := by
  obtain ⟨w,hw⟩ := h.symm.dvd
  have hw' : (p:ℝ)^(i+k)-p^i=(d:ℝ)*w := by exact_mod_cast hw
  rw [pow_add] at hw'
  refine ⟨w*(q:ℤ)^i*z,?_⟩
  push_cast
  rw [←hx]
  linear_combination (q:ℝ)^i*x*hw'

theorem CircleSet.anchor (h : CircleSet p q E) (hb : Bases p q) (hne : E.Nonempty) :
    ∃ k a, Anchor p q E k a := by
  obtain ⟨x,hx,d,hd,z,hz⟩ := h.torsion hb hne
  obtain ⟨i,k,hk,hp,hq⟩ := fixed_powers hd p q
  let a := (p:ℝ)^i*q^i*x
  refine ⟨k,a,((h.fst.pow i).mul (h.snd.pow i)) _ hx,?_,hk,fixes hz hp,?_⟩
  · refine ⟨d,hd,(p:ℤ)^i*q^i*z,?_⟩
    unfold a
    push_cast
    rw [←hz]
    ring
  unfold a
  rw [mul_comm ((p:ℝ)^i)]
  exact fixes hz hq

#print axioms CircleSet.anchor
end ThreeCubesResearch.ID
