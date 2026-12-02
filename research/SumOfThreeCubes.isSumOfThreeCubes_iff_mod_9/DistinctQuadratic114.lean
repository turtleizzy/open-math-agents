import CommonRadicand
import Mathlib.Data.Int.Sqrt

/-! The three pair-sum resolvents of an integral point at 114 generate at least
two distinct quadratic fields. We prove the corresponding integral square-class statement. -/
namespace ThreeCubesResearch.DistinctQuadratic114

open CommonRadicand

private theorem between (k t : ℤ) (hk : 0≤k) (lo : k^2<t^2) (hi : t^2<(k+1)^2) : False := by
  have ht : 0 ≤ |t| := abs_nonneg _
  have hs : |t|^2=t^2 := sq_abs _
  by_cases h : |t|≤k
  · nlinarith [mul_nonneg (show 0≤k-|t| by omega) (show 0≤k+|t| by omega)]
  · nlinarith [mul_nonneg (show 0≤|t|-(k+1) by omega) (show 0≤|t|+(k+1) by omega)]

/-- The only squares in d(d³−456) occur at pair sums zero and minus eight. -/
theorem square_values {d t : ℤ} (hs : rad 114 d=t^2) : d=0 ∨ d= -8 := by
  unfold rad at hs
  by_cases hp : 229≤d
  · exfalso
    apply between (d^2-1) t
    · nlinarith [mul_self_nonneg (d-1)]
    · nlinarith [mul_nonneg (show 0≤d-229 by omega) (show 0≤2*d by omega)]
    · nlinarith
  by_cases hn : d≤ -229
  · exfalso
    apply between (d^2) t (sq_nonneg _)
    · nlinarith
    · nlinarith [mul_nonneg (show 0≤ -229-d by omega) (show 0≤ -2*d by omega)]
  have check : ∀ i : Fin 457, let d := (i.val:ℤ)-228
      let r := rad 114 d
      Int.sqrt r * Int.sqrt r = r → d=0 ∨ d= -8 := by decide +kernel
  let i : Fin 457 := ⟨(d+228).toNat,by omega⟩
  have hi : (i.val:ℤ)-228 = d := by dsimp [i]; omega
  have e := (Int.exists_mul_self (rad 114 d)).mp ⟨t,by simpa [rad,pow_two] using hs.symm⟩
  simpa only [hi] using (check i (by simpa only [hi] using e))

theorem nonsquare {x y z : ℤ} (eq : x^3+y^3+z^3=114) (t : ℤ) :
    rad 114 (x+y)≠t^2 := by
  intro h
  rcases square_values h with e|e
  all_goals
    have eq8 := congrArg (fun a : ℤ => (a:ZMod 8)) eq
    have sum8 := congrArg (fun a : ℤ => (a:ZMod 8)) e
    push_cast at eq8 sum8
    have test : ∀ a b c : ZMod 8, a^3+b^3+c^3=114 → a+b≠0 := by decide
    exact test x y z eq8 (by simpa only [show (-8:ZMod 8)=0 by decide] using sum8)

theorem coefficient_cases (D : ℤ) (h : D.natAbs∣4459)
    (h3 : (D:ZMod 3)=1) (h8 : (D:ZMod 8)=1) : D=1 ∨ D=49 := by
  obtain ⟨u,v,hu,hv,he⟩ := exists_dvd_and_dvd_of_dvd_mul
    (show D.natAbs ∣ 7^3*13^1 from h)
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 7)).mp hu
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 13)).mp hv
  have signed : (D.natAbs:ℤ)=D ∨ (D.natAbs:ℤ)= -D := by
    rw [Int.natCast_natAbs]; exact abs_choice _
  rw [he] at signed
  push_cast at signed
  have test : ∀ i:Fin 4, ∀ j:Fin 2, ∀ neg:Bool,
      let u : ℤ := (if neg then -1 else 1)*7^i.val*13^j.val
      (u:ZMod 3)=1 → (u:ZMod 8)=1 → u=1 ∨ u=49 := by decide
  let a : Fin 4 := ⟨i,by omega⟩
  let b : Fin 2 := ⟨j,by omega⟩
  rcases signed with e|e
  · have k := test a b false
    dsimp [a,b] at k
    simp only [one_mul,e] at k
    exact k h3 h8
  · have en : (-1:ℤ)*7^i*13^j=D := by linear_combination -e
    have t := test a b true
    dsimp [a,b] at t
    rw [en] at t
    exact t h3 h8

/-- The radicands of the three pairs cannot all represent one rational square class.
Any shared rational square class has a squarefree integral representative D, and
integral radicands in this class are D times integer squares. -/
theorem different_classes {x y z D a b c : ℤ} (eq : x^3+y^3+z^3=114)
    (ea : rad 114 (x+y)=D*a^2) (eb : rad 114 (y+z)=D*b^2)
    (ec : rad 114 (z+x)=D*c^2) : False := by
  have dvdD (s t : ℤ) (h : s=D*t^2) : (D.natAbs:ℤ)∣s :=
    Int.natAbs_dvd.mpr ⟨t^2,h⟩
  have hd := common_divisor eq (dvdD _ _ ea) (dvdD _ _ eb) (dvdD _ _ ec)
  have eq9 := congrArg (fun i:ℤ => (i:ZMod 9)) eq
  have eq8 := congrArg (fun i:ℤ => (i:ZMod 8)) eq
  push_cast at eq9 eq8
  have eq3 : (D:ZMod 3)=1 := by
    let red : ZMod 9 →+* ZMod 3 := ZMod.castHom (by decide : 3∣9) _
    have z9 : ∀ x y z : ZMod 9, x^3+y^3+z^3=114 →
        red (x+y)*(red (x+y)^3-456)=1 := by decide
    have q := z9 x y z eq9
    simp only [map_add,map_intCast] at q
    have e := congrArg (fun i:ℤ => (i:ZMod 3)) ea
    unfold rad at e
    push_cast at e
    rw [q] at e
    exact (by decide : ∀ u v:ZMod 3, 1=u*v^2 → u=1) D a e
  have eqD8 : (D:ZMod 8)=1 := by
    have tab : ∀ x y z : ZMod 8, x^3+y^3+z^3=114 →
        (x+y)*((x+y)^3-456)=1 ∨ (y+z)*((y+z)^3-456)=1 ∨
        (z+x)*((z+x)^3-456)=1 := by decide
    have conv (u v t : ℤ) (h : rad 114 (u+v)=D*t^2)
        (p : ((u:ZMod 8)+v)*(((u:ZMod 8)+v)^3-456)=1) : (D:ZMod 8)=1 := by
      have e := congrArg (fun i:ℤ => (i:ZMod 8)) h
      unfold rad at e
      push_cast at e
      rw [p] at e
      exact (by decide : ∀ u v:ZMod 8, 1=u*v^2 → u=1) D t e
    rcases tab x y z eq8 with h|h|h
    · exact conv x y a ea h
    · exact conv y z b eb h
    · exact conv z x c ec h
  rcases coefficient_cases D hd eq3 eqD8 with h|h
  · exact nonsquare eq a (by simpa [h] using ea)
  · exact nonsquare eq (7*a) (by rw [ea,h]; ring)

#print axioms square_values
#print axioms nonsquare
#print axioms different_classes
end ThreeCubesResearch.DistinctQuadratic114
