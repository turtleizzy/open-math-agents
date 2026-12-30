import Dec30NXKOrigin

/-! At a unit argument the three local cube tests in a twisted Klein identity force a common divisor of all three terms. -/

namespace ThreeCubesResearch.NX
open Polynomial

set_option maxHeartbeats 2000000

namespace Klein

set_option synthInstance.maxHeartbeats 600000 in
set_option synthInstance.maxSize 8192 in
set_option maxRecDepth 16000 in
theorem three_test : ∀ x y z : ZMod 9,
    3*(x+y+z)=0 → x+y+z≠0 →
    x^3=x → y^3=y → z^3=z → x=y ∧ y=z := by decide +kernel

theorem equal_mod {w x y z : ℤ} (h : x+y+z=3*w) (hw : ¬3 ∣ w)
    (i : Toric.ModCube 9 x) (j : Toric.ModCube 9 y) (k : Toric.ModCube 9 z) :
    (9:ℤ) ∣ x-y ∧ (9:ℤ) ∣ y-z := by
  have e := congrArg (fun t : ℤ => (t:ZMod 9)) h
  push_cast at e
  have m : (3:ZMod 9)*w≠0 := by
    intro a
    have q : (9:ℤ) ∣ 3*w := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp (by push_cast;exact a)
    obtain ⟨r,hr⟩ := q
    exact hw ⟨r,by omega⟩
  obtain ⟨a,b⟩ := three_test _ _ _
    (by rw [e,←mul_assoc,show (3:ZMod 9)*3=0 by decide,zero_mul])
    (by rw [e];exact m) (cube_cast i) (cube_cast j) (cube_cast k)
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp (by push_cast;exact sub_eq_zero.mpr a),
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp (by push_cast;exact sub_eq_zero.mpr b)⟩

variable {a b c : ℤ[X]} {w : ℤ}

theorem Section.vanish (s : Section a b c) (hw : ¬3 ∣ w)
    (i : Toric.ModCube 9 (w^3*a.eval w*b.eval w^2))
    (j : Toric.ModCube 9 (b.eval w*c.eval w^2))
    (k : Toric.ModCube 9 (c.eval w*a.eval w^2)) :
    c.eval 0=0 := by
  have row := s.row w
  unfold Rows at row
  obtain ⟨⟨m,hm⟩,⟨n,hn⟩⟩ := equal_mod row.level hw i j k
  by_contra h
  refine forbidden s.transform (s.origin h) hw ⟨w^2*m,?_⟩ ⟨w^2*n,?_⟩
  · simp only [eval_mul,eval_pow,eval_X]
    linear_combination w^2*hm
  simp only [eval_mul,eval_pow,eval_X]
  linear_combination w^2*hn

theorem Section.primitive (s : Section a b c) (hw : ¬3 ∣ w)
    (i : Toric.ModCube 9 (w^3*a.eval w*b.eval w^2))
    (j : Toric.ModCube 9 (b.eval w*c.eval w^2))
    (k : Toric.ModCube 9 (c.eval w*a.eval w^2))
    (pr : Toric.Primitive (w^3*a.eval w*b.eval w^2) (b.eval w*c.eval w^2)
      (c.eval w*a.eval w^2)) : IsUnit w := by
  obtain ⟨r,hr⟩ : X ∣ c := by
    have q : X-C (0:ℤ) ∣ c := Polynomial.dvd_iff_isRoot.mpr (s.vanish hw i j k)
    simpa using q
  obtain ⟨x,y,z,h⟩ := pr
  rw [hr,eval_mul,eval_X] at h
  exact isUnit_of_dvd_one
    ⟨x*w^2*a.eval w*b.eval w^2+y*b.eval w*w*r.eval w^2+z*r.eval w*a.eval w^2,
      by linear_combination -h⟩

#print axioms equal_mod
#print axioms Section.vanish
#print axioms Section.primitive
end Klein

end ThreeCubesResearch.NX
