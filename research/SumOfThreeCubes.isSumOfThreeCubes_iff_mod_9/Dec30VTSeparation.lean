import Dec30VTGap

/-! A single explicit finite set contains every common prime of two labels in a short window. -/
namespace ThreeCubesResearch.VT.Index

open NX.Toric PellGrid WT Finset

set_option maxHeartbeats 1800000

variable {n : ℤ} {P : Test} (s : Seed n P) {p i j L : ℕ}

noncomputable def markAt (j : ℕ) := (point s j).a*(point s j).c^2

section
variable [hp : Fact p.Prime]

theorem root (u : (s.u:ZMod p)≠0) (v : (s.v:ZMod p)≠0)
    (a : (markAt s i:ZMod p)=0) :
    ((s.walk i).1:ZMod p) = -(s.v:ZMod p)^3*n ∧
    ((s.walk i).2:ZMod p)^2=((s.v:ZMod p)*n)^2 := by
  let g := point s i
  have k := congrArg (Int.cast (R:=ZMod p)) (sphere s i)
  have l := congrArg (Int.cast (R:=ZMod p)) g.mixed.row.level
  change ((g.a*g.c^2:ℤ):ZMod p)=0 at a
  push_cast at a k l
  have c : (g.c:ZMod p)=0 := by
    rcases mul_eq_zero.mp a with z|z
    · change (s.v:ZMod p)^3*g.a*g.b=(s.u:ZMod p)^3*g.c^2 at k
      rw [z,mul_zero,zero_mul] at k
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp k.symm).resolve_left (pow_ne_zero _ u))
    exact eq_zero_of_pow_eq_zero z
  have b : (g.a:ZMod p)*g.b=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 v)
    change (s.v:ZMod p)^3*g.a*g.b=(s.u:ZMod p)^3*g.c^2 at k
    rw [←mul_assoc,k,c]
    ring
  rw [←g.x,←g.y]
  unfold X Y
  push_cast
  rw [c]
  rw [c,add_zero] at l
  constructor
  · ring
  rw [←l]
  linear_combination -4*(s.v:ZMod p)^2*b

theorem common_prime (u : (s.u:ZMod p)≠0) (v : (s.v:ZMod p)≠0) (z : (n:ZMod p)≠0)
    (a : (markAt s i:ZMod p)=0) (b : (markAt s (i+j):ZMod p)=0) :
    (delta s j:ZMod p)=0 := by
  obtain ⟨x,y⟩ := root s u v a
  have w := (root s u v b).1
  rw [(move s i j).1] at w
  change ((_:ℤ):ZMod p)=_ at w
  push_cast at w
  rw [show (discr s.u s.v:ZMod p)=(s.v:ZMod p)*ell s.u s.v by rw [←Int.cast_mul];rfl] at w
  rw [x] at w
  unfold delta
  push_cast
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 v) z)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp y with t|t
  · rw [t] at w
    linear_combination -((s.v:ZMod p)*((step s^j).x-1)+(ell s.u s.v:ZMod p)*(step s^j).y)*w
  rw [t] at w
  linear_combination -((s.v:ZMod p)*((step s^j).x-1)-(ell s.u s.v:ZMod p)*(step s^j).y)*w

end

def mask (L : ℕ) := (n*s.u*s.v).natAbs * ∏ j ∈ range L, (delta s (j+1)).natAbs

theorem mask_pos (L : ℕ) : 0 < mask s L :=
  Nat.mul_pos (Int.natAbs_pos.mpr (mul_ne_zero (mul_ne_zero s.nz s.neg.ne) s.pos.ne'))
    (prod_pos fun j _ => Int.natAbs_pos.mpr (delta_ne s (Nat.succ_pos j)))

theorem cast_dvd {x : ℤ} : (x:ZMod p)=0 ↔ p∣x.natAbs := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd,←Int.natAbs_dvd_natAbs,Int.natAbs_natCast]

theorem separated (h : p.Prime) (e : ¬p∣mask s L) (d : 0<j) (l : j≤L)
    (a : p∣(markAt s i).natAbs) : ¬p∣(markAt s (i+j)).natAbs := by
  let : Fact p.Prime := ⟨h⟩
  have w : ((n*s.u*s.v:ℤ):ZMod p)≠0 :=
    fun z => e (dvd_mul_of_dvd_left (cast_dvd.mp z) _)
  push_cast at w
  have b := left_ne_zero_of_mul w
  intro t
  have g := common_prime s (right_ne_zero_of_mul b) (right_ne_zero_of_mul w)
    (left_ne_zero_of_mul b) (cast_dvd.mpr a) (cast_dvd.mpr t)
  apply e
  apply dvd_mul_of_dvd_right
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero d.ne'
  exact (cast_dvd.mp g).trans (dvd_prod_of_mem (fun j => (delta s (j+1)).natAbs)
    (mem_range.mpr (show j<L by omega)))

#print axioms separated

end ThreeCubesResearch.VT.Index
