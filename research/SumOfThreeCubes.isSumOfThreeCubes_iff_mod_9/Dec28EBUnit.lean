import Dec28EBNumbers
import Dec28EBPrime

namespace ThreeCubesResearch.QuadraticContact

local notation "v" => padicValRat 3
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

variable {x y : ℚ} {i : ℤ}

theorem H.addLo (h : H x i) (e : E y i) : H (x+y) i := h.add e.high

theorem H.root (h : H (x^3) 1) : H x 1 := by
  by_cases z : x=0
  · exact Or.inl z
  have r := ((order z).pow 3).full h
  right
  omega

theorem H.intThree {a : ℤ} (e : 3∣a) : H (a:ℚ) 1 := by
  obtain ⟨r,rfl⟩ := e
  push_cast
  exact e3.high.mul (integral r)

theorem E.modThree (e : E x 0) : H (x-1) 1 ∨ H (x+1) 1 := by
  obtain ⟨a,b,nb,c,f⟩ := BinaryContact.primitive x
  have u : ¬3∣b := by
    intro db
    have da : 3∣a := by
      by_contra na
      have ga := integer na
      rw [←f] at ga
      have := ga.full (e.high.mul (H.intThree db))
      omega
    exact BinaryContact.primitive_pair (show Prime (3:ℤ) from Int.prime_iff_natAbs_prime.mpr Nat.prime_three) c da db
  have d := integer u
  have j : ¬3∣a := fun g => by
    have r := H.intThree g
    rw [←f] at r
    have := (e.mul d).full r
    omega
  have alt : 3∣a-b ∨ 3∣a+b := by
    have zz : ∀ p q : ZMod 3, p≠0 → q≠0 → p-q=0 ∨ p+q=0 := by decide +kernel
    have eq (t : ℤ) : (t:ZMod 3)=0 ↔ 3∣t := ZMod.intCast_zmod_eq_zero_iff_dvd ..
    rw [←eq,←eq,Int.cast_sub,Int.cast_add]
    exact zz _ _ (fun s => j ((eq a).mp s)) (fun s => u ((eq b).mp s))
  rcases alt with k|k
  · left
    have r := (H.intThree k).div d
    push_cast at r
    rw [←f] at r
    exact r.ofEq (by field_simp [d.ne])
  right
  have r := (H.intThree k).div d
  push_cast at r
  rw [←f] at r
  exact r.ofEq (by field_simp [d.ne])

theorem H.cubeDiff (h : H (x-y) 1) (u : H x 0) (w : H y 0) :
    H (x^3-y^3) 2 := by
  have r := (h.pow 3).lower (show (2:ℤ)≤3*1 by decide)
  have s := ((e3.high.mul u).mul w).mul h
  exact (r.add s).ofEq (by ring)

theorem unitPlus (a : E x 0) (b : E (x^3-1) 0) : H (x+1) 1 ∧ H (x^3+1) 2 := by
  have h := a.modThree.resolve_left (fun q => by
    have := b.full (q.cubeDiff a.high e1.high)
    omega)
  refine ⟨h,?_⟩
  have d : H (x- -1) 1 := by simpa using h
  exact (d.cubeDiff a.high e1.neg.high).ofEq (by ring)

theorem quad (h : H x 0) : E (2+x+x^2) 0 := by
  by_cases a : H (2*x+1) 1
  · have g := e7.plus (a.pow 2) (by decide)
    exact (g.div e4).ofEq (by ring)
  have z : 2*x+1≠0 := fun t => a (Or.inl t)
  have r : E (2*x+1) 0 := ⟨z,by
    have l := ((e2.high.mul h).add e1.high).resolve_left z
    have u : ¬1≤v (2*x+1) := fun t => a (Or.inr t)
    omega⟩
  have d : H ((2*x+1)^2-1) 1 :=
    ((r.modThree.elim
      (fun w => w.mul (r.high.add e1.high))
      (fun w => (r.high.sub e1.high).mul w)) : H ((2*x+1-1)*(2*x+1+1)) 1).ofEq (by ring)
  exact ((e8.plus d (by decide)).div e4).ofEq (by ring)

#print axioms unitPlus
#print axioms quad

end ThreeCubesResearch.QuadraticContact
