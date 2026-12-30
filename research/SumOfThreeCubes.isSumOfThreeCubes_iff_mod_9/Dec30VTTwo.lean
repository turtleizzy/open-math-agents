import Dec30VTOne

/-! If one entry is already a cube, the other two share their support. -/
namespace ThreeCubesResearch.VT.Solo

open Finset CubeDetect WT NX.Toric

set_option maxHeartbeats 1800000

variable {a b c d n : ℤ} {p : ℕ}

theorem recover (q : Row n a b c d) (r : Primitive a b c) (l : d≠0)
    (g : ¬Noncube a) (h : ¬Noncube b) : Menu.Cubes a b c := by
  unfold Noncube at g h
  push Not at g h
  obtain ⟨x,v⟩ := g
  obtain ⟨y,w⟩ := h
  have t : (b:ℚ)≠0 := by exact_mod_cast (q.nz l).2.1
  apply q.ratio l r
  exact ⟨x/y,by rw [div_pow,v,w,mul_div_cancel₀ _ t]⟩

theorem together (q : Row n a b c d) (l : d≠0) (g : ¬Noncube a) (v : p∈support b) :
    0<ordAt p c ∧ 3≤ordAt p (b*c) := by
  obtain ⟨u,x,y⟩ := q.nz l
  have i := cube_valuation u g p
  have j : ¬3∣ordAt p b := (mem_filter.mp v).2
  have w := counts q l p
  rw [ord_mul _ x y]
  omega

theorem overlap (q : Row n a b c d) (l : d≠0) (g : ¬Noncube a) :
    (volume b:ℤ) ∣ n-a ∧ (volume b:ℤ)^3 ∣ b*c := by
  have y : (volume b:ℤ) ∣ c := by
    simpa only [pow_one] using divides (a:=b) (e:=1) (m:=c)
      (fun _ v => (together q l g v).1)
  rw [show n-a=b+c by linear_combination -q.level]
  exact ⟨dvd_add (divides_self _) y,divides fun _ v => (together q l g v).2⟩

theorem fourth (q : Row n a b c d) (l : d≠0) (g : ¬Noncube a) (h : Noncube b) :
    (volume b)^4 ≤ (n.natAbs+1)*d.natAbs^3 := by
  obtain ⟨an,bn,cn⟩ := q.nz l
  obtain ⟨x,y⟩ := overlap q l g
  have e : n-a≠0 := by
    intro j
    obtain ⟨p,v⟩ := Log.not_empty h
    have z : ¬3∣ordAt p b := (mem_filter.mp v).2
    have u := cube_valuation an g p
    have w := counts q l p
    have k : c= -b := by linear_combination q.level+j
    rw [k,show ordAt p (-b)=ordAt p b by simp [ordAt]] at w
    omega
  have v := (Nat.le_of_dvd (Int.natAbs_pos.mpr e) (Int.natAbs_dvd_natAbs.mpr x)).trans
    (Int.natAbs_sub_le n a)
  rw [Int.natAbs_natCast] at v
  have u := Nat.le_of_dvd (Int.natAbs_pos.mpr (mul_ne_zero bn cn)) (Int.natAbs_dvd_natAbs.mpr y)
  rw [Int.natAbs_pow,Int.natAbs_natCast] at u
  have w : a.natAbs * (b*c).natAbs=d.natAbs^3 := by
    rw [←Int.natAbs_mul,←mul_assoc,q.cube,Int.natAbs_pow]
  have i : (b*c).natAbs≤d.natAbs^3 :=
    (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr an)).trans_eq w
  calc
    _ = volume b * (volume b)^3 := by ring
    _ ≤ (n.natAbs+a.natAbs)*(b*c).natAbs := Nat.mul_le_mul v u
    _ ≤ _ := by rw [add_mul,w,add_mul,one_mul]; gcongr

#print axioms recover
#print axioms overlap
#print axioms fourth

end ThreeCubesResearch.VT.Solo
