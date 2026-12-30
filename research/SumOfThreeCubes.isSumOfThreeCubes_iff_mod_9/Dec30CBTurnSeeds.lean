import Dec30CBTurnGrid

/-! Two explicit starting conics for every level congruent to twelve modulo twenty-seven. -/

namespace ThreeCubesResearch.Bridge

open NX.Toric

set_option maxHeartbeats 2500000

namespace Turn

variable {w n : ℤ}

def v (w : ℤ) := w^2-w+1
def q (w : ℤ) := 1-4*w-8*w^2

theorem at_four (h : w%9=4) : (w:ZMod 9)=4 :=
  (show (w:ZMod 9)=((4:ℤ):ZMod 9) from
    (ZMod.intCast_eq_intCast_iff' _ _ _).mpr h).trans (by norm_num)

theorem local_data (h : w%9=4) : Local w (w+1) ∧ Local w (v w) ∧ Local w (q w) := by
  have c : IsCoprime 3 w := ⟨-(w/3),1,by omega⟩
  exact ⟨away ⟨1,by ring⟩ c,away ⟨w-1,by unfold v;ring⟩ c,
    away ⟨-4-8*w,by unfold q;ring⟩ c⟩

def first (h : w%9=4) : Anchor w where
  a := (w+1)^2
  b := v w*w^3
  c := -(w+1)*(v w)^2
  d := -w*(w+1)*v w
  cls := h
  row := ⟨by unfold v;ring,by ring⟩
  ar := by push_cast;rw [at_four h];decide
  br := by unfold v;push_cast;rw [at_four h];decide
  cr := by unfold v;push_cast;rw [at_four h];decide
  signs := by
    have k : 0 < w*(w+1) := by
      rcases show w≤ -5 ∨ 4≤w by omega with f|f
      · exact mul_pos_of_neg_of_neg (by omega) (by omega)
      exact mul_pos (by omega) (by omega)
    have i : 0 < v w := by unfold v;nlinarith [sq_nonneg (2*w-1)]
    have j : w≠0 := by omega
    left
    rw [show v w*w^3*(-(w+1)*(v w)^2)= -(w*(w+1)*w^2*(v w)^3) by ring]
    exact neg_neg_of_pos (mul_pos (mul_pos k (sq_pos_of_ne_zero j)) (by positivity))
  cw := by right;exact ⟨-w^4+w^3-w^2-w+1,by unfold v;ring⟩
  aw := by rw [sq];exact (local_data h).1.mul (local_data h).1
  bw := by rw [mul_comm];exact (local_data h).2.1.scale w

def second (h : w%9=4) : Anchor w where
  a := 64*w^3*(w+1)^2
  b := -(w+1)*(q w)^2
  c := q w
  d := -4*w*(w+1)*q w
  cls := h
  row := ⟨by unfold q;ring,by ring⟩
  ar := by push_cast;rw [at_four h];decide
  br := by unfold q;push_cast;rw [at_four h];decide
  cr := by unfold q;push_cast;rw [at_four h];decide
  signs := by
    have j : q w<0 := by
      unfold q
      rcases show w≤ -5 ∨ 4≤w by omega with f|f
      · nlinarith [sq_nonneg (w+5)]
      nlinarith
    rcases show w≤ -5 ∨ 4≤w by omega with f|f
    · exact .inl (mul_neg_of_pos_of_neg
        (mul_pos (by omega) (sq_pos_of_ne_zero j.ne)) j)
    exact .inr ⟨mul_neg_of_neg_of_pos (by omega) (sq_pos_of_ne_zero j.ne),j,by omega⟩
  cw := .inl ⟨-4-8*w,by unfold q;ring⟩
  aw := by
    rw [show 64*w^3*(w+1)^2=(4*w)^3*((w+1)*(w+1)) by ring]
    exact ((local_data h).1.mul (local_data h).1).scale (4*w)
  bw := by
    rw [sq]
    exact (local_data h).1.neg.mul ((local_data h).2.2.mul (local_data h).2.2)

theorem first_test {h : w%9=4} (e : (first h).Sol) :
    (first h).Test e ↔ ¬3∣e.y ∧ CubeMod w (e.x+e.y) := by
  have l : (first h).scalar e ≡ e.x+e.y [ZMOD w] := by
    apply Int.modEq_of_dvd
    refine ⟨(-w^4+w^3-w^2-w+1-v w*w^2)*e.y,?_⟩
    change e.x+e.y-(e.x+(v w*w^3- -(w+1)*(v w)^2)*e.y)=_
    have j : v w*w^3- -(w+1)*(v w)^2=1-w*(-w^4+w^3-w^2-w+1-v w*w^2) := by
      unfold v;ring
    rw [j];ring
  exact and_congr_right fun _ => ⟨fun i => i.change l,fun i => i.change l.symm⟩

theorem second_test {h : w%9=4} (e : (second h).Sol) :
    (second h).Test e ↔ ¬3∣e.y ∧ CubeMod w (e.x-2*e.y) := by
  have l : (second h).scalar e ≡ e.x-2*e.y [ZMOD w] := by
    apply Int.modEq_of_dvd
    refine ⟨((q w)^2+(-4-8*w)*(q w+2))*e.y,?_⟩
    change e.x-2*e.y-(e.x+(-(w+1)*(q w)^2-q w)*e.y)=_
    have j : -(w+1)*(q w)^2-q w= -2-w*((q w)^2+(-4-8*w)*(q w+2)) := by
      unfold q;ring
    rw [j];ring
  exact and_congr_right fun _ => ⟨fun i => i.change l,fun i => i.change l.symm⟩

theorem two_grids {h : w%9=4} {e : (first h).Sol} {f : (second h).Sol}
    (i : (¬3∣e.y ∧ CubeMod w (e.x+e.y)) ∨ (¬3∣f.y ∧ CubeMod w (f.x-2*f.y)))
    (j : n=3*w ∨ n= -(3*w)) :
    Grid n (Full (3*n)) ∧ ∀ bad : Finset ℚ,
      Grid n (fun a b c d => Full (3*n) a b c d ∧ Free bad a c) := by
  rcases i with t|t
  · exact ((first_test _).mpr t).grid j
  exact ((second_test _).mpr t).grid j

#print axioms first
#print axioms second
#print axioms first_test
#print axioms second_test
#print axioms two_grids

end Turn

end ThreeCubesResearch.Bridge
