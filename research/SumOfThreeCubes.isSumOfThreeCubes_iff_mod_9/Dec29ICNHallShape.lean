import Dec29ICNHallDerivative

/-! Square completion and the next coefficient at infinity. -/
namespace ThreeCubesResearch.ICN.Hall.Barrier
open Polynomial

noncomputable def f (a c : P) := 4*a^2+13*a*c+32*c^2

theorem complete (a w c r A : P) :
    second a w c r (8*A+13*c) = 16 * gap a w c r (f A c) + 343*c^9*r^3 := by
  unfold second gap f
  ring

theorem next (a w c r g v : P) (hr : v^2 = g*r) :
    16*g^3*gap a w c r (f (a*g) c) =
      shift (4*(a*g)-13*c) w c v * f (a*g) c + c^2*w^6*(41*(a*g)+416*c) := by
  unfold shift gap main f
  rw [show v^6 = (g*r)^3 by rw [←hr];ring]
  ring

theorem shapes {A c : P} (h : c.natDegree < A.natDegree) (hc : c ≠ 0) :
    (4*A-13*c).natDegree = A.natDegree ∧
    (8*A+13*c).natDegree = A.natDegree ∧
    (41*A+416*c).natDegree = A.natDegree ∧
    (f A c).natDegree = 2*A.natDegree := by
  have ha : A ≠ 0 := by rintro rfl; simp at h
  have d (i : P) (e : i ≠ 0) (z : i.natDegree = 0) :
      (i*A).natDegree = A.natDegree ∧ (i*c).natDegree = c.natDegree :=
    ⟨by rw [natDegree_mul e ha,z,zero_add],by rw [natDegree_mul e hc,z,zero_add]⟩
  have e4 := d 4 (by norm_num) (by rw [natDegree_ofNat])
  have e8 := d 8 (by norm_num) (by rw [natDegree_ofNat])
  have e13 := d 13 (by norm_num) (by rw [natDegree_ofNat])
  have e41 := d 41 (by norm_num) (by rw [natDegree_ofNat])
  have e416 := d 416 (by norm_num) (by rw [natDegree_ofNat])
  refine ⟨?_,?_,?_,?_⟩
  · rw [natDegree_sub_eq_left_of_natDegree_lt (by rwa [e4.1,e13.2]),e4.1]
  · rw [natDegree_add_eq_left_of_natDegree_lt (by rwa [e8.1,e13.2]),e8.1]
  · rw [natDegree_add_eq_left_of_natDegree_lt (by rwa [e41.1,e416.2]),e41.1]
  have s : (4*A^2).natDegree = 2*A.natDegree := by
    rw [natDegree_mul (by norm_num) (pow_ne_zero _ ha),natDegree_ofNat,natDegree_pow,zero_add]
  have t : (13*A*c).natDegree < 2*A.natDegree := by
    rw [natDegree_mul (by simp [ha]) hc,e13.1]
    omega
  have u : (32*c^2).natDegree < 2*A.natDegree := by
    rw [natDegree_mul (by norm_num) (pow_ne_zero _ hc),natDegree_ofNat,natDegree_pow]
    omega
  have z : (4*A^2+13*A*c).natDegree = 2*A.natDegree := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by rwa [s]),s]
  unfold f
  rw [natDegree_add_eq_left_of_natDegree_lt (by rwa [z]),z]

theorem degree_after_next {a g w c r v : P} (hr : v^2 = g*r)
    (hg : g ≠ 0) (hw : w ≠ 0) (hc : c ≠ 0)
    (h : c.natDegree < (a*g).natDegree)
    (small : 3*g.natDegree+(gap a w c r (f (a*g) c)).natDegree <
      2*c.natDegree+6*w.natDegree+(a*g).natDegree) :
    shift (4*(a*g)-13*c) w c v ≠ 0 ∧
    (shift (4*(a*g)-13*c) w c v).natDegree + (a*g).natDegree =
      2*c.natDegree+6*w.natDegree := by
  obtain ⟨_,_,d1,d2⟩ := shapes h hc
  have n1 : 41*(a*g)+416*c ≠ 0 := by
    intro e
    rw [e,natDegree_zero] at d1
    omega
  have n2 : f (a*g) c ≠ 0 := by
    intro e
    rw [e,natDegree_zero] at d2
    omega
  have b : (c^2*w^6*(41*(a*g)+416*c)).natDegree =
      2*c.natDegree+6*w.natDegree+(a*g).natDegree := by
    rw [natDegree_mul (by simp [hc,hw]) n1,natDegree_mul (pow_ne_zero _ hc) (pow_ne_zero _ hw),
      natDegree_pow,natDegree_pow,d1]
  have sl : (16*g^3*gap a w c r (f (a*g) c)).natDegree <
      (c^2*w^6*(41*(a*g)+416*c)).natDegree := by
    rw [b]
    refine lt_of_le_of_lt natDegree_mul_le ?_
    rw [natDegree_mul (by norm_num) (pow_ne_zero _ hg),natDegree_ofNat,natDegree_pow,zero_add]
    exact small
  have eq := natDegree_sub_eq_right_of_natDegree_lt sl
  rw [next _ _ _ _ _ _ hr, add_sub_cancel_right, b] at eq
  have ne : shift (4*(a*g)-13*c) w c v ≠ 0 := by
    intro e
    rw [e, zero_mul,natDegree_zero] at eq
    omega
  rw [natDegree_mul ne n2,d2] at eq
  exact ⟨ne,by omega⟩

#print axioms complete
#print axioms next
#print axioms shapes
#print axioms degree_after_next
end ThreeCubesResearch.ICN.Hall.Barrier
