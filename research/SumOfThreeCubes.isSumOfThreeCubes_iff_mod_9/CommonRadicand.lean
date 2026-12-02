import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-! Simultaneous divisors of the three quadratic resolvent radicands. -/
namespace ThreeCubesResearch.CommonRadicand

def rad (n d : ℤ) : ℤ := d*(d^3-4*n)

/- The three homogeneous coefficients come from inverting the polynomial
(1+u-v)^3+(1-u+v)^3+(-1+u+v)^3-2 in Q[u,v]/(u^4-u,v^4-v).
Denominators clear at 26754. The ring identity below verifies the certificate. -/
private def first (a b c : ℤ) : ℤ :=
    b^2*(22295*a^3 - 1372*a^2*c - 1372*a*c^2 - 14572*c^3)
    + 2*b*(35672*a^4 + 32928*a^3*c - 3225*a^2*c^2 - 24602*a*c^3 - 21858*c^4)
    + 84721*a^5 - 379602*a^4*c + 105159*a^3*c^2 - 23278*a^2*c^3 + 254064*a*c^4 - 43716*c^5

private def second (a b c : ℤ) : ℤ :=
    -2*b^3*(11639*a^2 + 24602*a*c + 7286*c^2)
    + a*b^2*(61443*a^2 - 6450*a*c - 1372*c^2)
    + 2*a^2*b*(-62769*a^2 + 11070*a*c - 686*c^2)
    + 4459*a^3*(19*a^2 + 16*a*c + 5*c^2)

private def multiplier (a b c : ℤ) : ℤ :=
    b^3*(22295*a^3 - 1372*a^2*c - 1372*a*c^2 - 14572*c^3)
    + a*b^2*(4459*a^3 + 3087*a^2*c + 1782*a*c^2 - 1372*c^3)
    + a^2*b*(4459*a^3 + 3186*a^2*c + 3087*a*c^2 - 1372*c^3)
    + 4459*a^3*(-6*a^3 + a^2*c + a*c^2 + 5*c^3)

private theorem certificate (a b c : ℤ) :
    26754*a^9 = multiplier a b c *
      ((a+b-c)^3+(a-b+c)^3+(-a+b+c)^3-2*a^3) -
      first a b c*(b^4-a^3*b) - second a b c*(c^4-a^3*c) := by
  unfold multiplier first second
  ring

/-- A common divisor of the radicands divides this multiple of any chosen pair sum. -/
theorem coordinate_power {a b c n m : ℤ} (target : (a+b-c)^3+(a-b+c)^3+(-a+b+c)^3=8*n)
    (ha : m∣rad n a) (hb : m∣rad n b) (hc : m∣rad n c) :
    m∣26754*a^10 := by
  have h := certificate a b c
  rw [target] at h
  have identity : 26754*a^10 =
      (-2*multiplier a b c+b*first a b c+c*second a b c)*rad n a -
      a*first a b c*rad n b - a*second a b c*rad n c := by
    unfold rad
    linear_combination a*h
  rw [identity]
  exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _))
    (dvd_mul_of_dvd_right hc _)

private theorem pair_gcd {x y z : ℤ} (target : x^3+y^3+z^3=114) :
    (x+y).natAbs.gcd ((y+z).natAbs.gcd (z+x).natAbs) = 1 := by
  let g := (x+y).natAbs.gcd ((y+z).natAbs.gcd (z+x).natAbs)
  have ha : (g:ℤ)∣x+y := Int.natCast_dvd.mpr (Nat.gcd_dvd_left ..)
  have hb : (g:ℤ)∣y+z := Int.natCast_dvd.mpr ((Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_left ..))
  have hc : (g:ℤ)∣z+x := Int.natCast_dvd.mpr ((Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_right ..))
  obtain ⟨a,ea⟩ := ha
  obtain ⟨b,eb⟩ := hb
  obtain ⟨c,ec⟩ := hc
  have cubic : ((g:ℤ)^3)∣912 := by
    refine ⟨(a-b+c)^3+(a+b-c)^3+(-a+b+c)^3, ?_⟩
    calc
      (912:ℤ) = ((x+y)-(y+z)+(z+x))^3+((x+y)+(y+z)-(z+x))^3+
          (-(x+y)+(y+z)+(z+x))^3 := by linear_combination -8*target
      _ = _ := by rw [ea,eb,ec]; ring
  have cu : g^3∣912 := by exact_mod_cast cubic
  have small : g≤9 := by
    by_contra! h
    have l := Nat.pow_le_pow_left h 3
    have u := Nat.le_of_dvd (by decide : 0<912) cu
    norm_num at l
    omega
  change g=1
  have cases : ∀ k : Fin 10, k.val^3∣912 → k.val=1 ∨ k.val=2 := by decide
  rcases cases ⟨g,by omega⟩ cu with h|h
  · exact h
  · change g=2 at h
    rw [h] at ea eb ec
    have check : ∀ x y z : ZMod 4, x^3+y^3+z^3=114 →
        ¬(2*(x+y)=0 ∧ 2*(y+z)=0 ∧ 2*(z+x)=0) := by decide
    have eq4 := congrArg (fun v:ℤ => (v:ZMod 4)) target
    push_cast at eq4
    exfalso
    apply check x y z eq4
    have conv (u v t : ℤ) (e : u+v=(2:ℤ)*t) :
        (2:ZMod 4)*((u:ZMod 4)+v)=0 := by
      have ee := congrArg (fun i:ℤ => (i:ZMod 4)) e
      push_cast at ee
      rw [ee,←mul_assoc,show (2:ZMod 4)*2=0 by decide,zero_mul]
    exact ⟨conv x y a ea,conv y z b eb,conv z x c ec⟩

/-- A homogeneous bound valid for all targets and all three pair sums. -/
theorem divisor_times_pair_gcd {x y z n : ℤ} {m : ℕ} (target : x^3+y^3+z^3=n)
    (ha : (m:ℤ)∣rad n (x+y)) (hb : (m:ℤ)∣rad n (y+z))
    (hc : (m:ℤ)∣rad n (z+x)) :
    m∣26754*((x+y).natAbs.gcd ((y+z).natAbs.gcd (z+x).natAbs))^10 := by
  have perm (u v w : ℤ) (sum : u^3+v^3+w^3=n) (h1 : (m:ℤ)∣rad n (u+v))
      (h2 : (m:ℤ)∣rad n (v+w)) (h3 : (m:ℤ)∣rad n (w+u)) :
      m∣26754*(u+v).natAbs^10 := by
    have h := coordinate_power (by linear_combination 8*sum) h1 h2 h3
    simpa [Int.natAbs_mul,Int.natAbs_pow] using Int.natCast_dvd.mp h
  have h := Nat.dvd_gcd (perm x y z target ha hb hc)
    (Nat.dvd_gcd (perm y z x (by linear_combination target) hb hc ha)
      (perm z x y (by linear_combination target) hc ha hb))
  simpa only [Nat.gcd_mul_left,Nat.pow_gcd_pow] using h

/-- Independently of the cube sum, the three radicands at a primitive triple have
no common divisor outside 2³·3·7³·13. -/
theorem primitive_common_divisor {x y z n : ℤ} {m : ℕ} (target : x^3+y^3+z^3=n)
    (primitive : x.natAbs.gcd (y.natAbs.gcd z.natAbs)=1)
    (ha : (m:ℤ)∣rad n (x+y)) (hb : (m:ℤ)∣rad n (y+z))
    (hc : (m:ℤ)∣rad n (z+x)) : m∣107016 := by
  let g := (x+y).natAbs.gcd ((y+z).natAbs.gcd (z+x).natAbs)
  have ha' : (g:ℤ)∣x+y := Int.natCast_dvd.mpr (Nat.gcd_dvd_left ..)
  have hb' : (g:ℤ)∣y+z := Int.natCast_dvd.mpr ((Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_left ..))
  have hc' : (g:ℤ)∣z+x := Int.natCast_dvd.mpr ((Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_right ..))
  have twice (a b c : ℤ) (hab : (g:ℤ)∣a+b) (hbc : (g:ℤ)∣b+c) (hca : (g:ℤ)∣c+a) :
      g∣2*a.natAbs := by
    have v := dvd_sub (dvd_add hab hca) hbc
    rw [show (a+b)+(c+a)-(b+c)=2*a by ring] at v
    simpa [Int.natAbs_mul] using Int.natCast_dvd.mp v
  have gt := Nat.dvd_gcd (twice x y z ha' hb' hc')
    (Nat.dvd_gcd (twice y z x hb' hc' ha') (twice z x y hc' ha' hb'))
  rw [Nat.gcd_mul_left,Nat.gcd_mul_left,primitive,mul_one] at gt
  have raw : m∣26754*g^10 := divisor_times_pair_gcd target ha hb hc
  have full : m∣2^11*13377 := raw.trans (Nat.mul_dvd_mul_left 26754 (pow_dvd_pow_of_dvd gt 10))
  have even : ¬16∣m := by
    intro hm
    have zero (d : ℤ) (h : (m:ℤ)∣rad n d) :
        (d:ZMod 16)*((d:ZMod 16)^3-4*n)=0 := by
      have div := (show (16:ℤ)∣m by exact_mod_cast hm).trans h
      have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).mpr div
      unfold rad at e
      push_cast at e
      exact e
    have lifted := congrArg (fun i:ℤ => (i:ZMod 16)) target
    push_cast at lifted
    have ta := zero _ ha
    have tb := zero _ hb
    have tc := zero _ hc
    push_cast at ta tb tc
    rw [←lifted] at ta tb tc
    have tab : ∀ x y z:ZMod 16, let n:=x^3+y^3+z^3
        (x+y)*((x+y)^3-4*n)=0 → (y+z)*((y+z)^3-4*n)=0 →
        (z+x)*((z+x)^3-4*n)=0 → 8*x=0 ∧ 8*y=0 ∧ 8*z=0 := by decide +kernel
    obtain ⟨tx,ty,tz⟩ := tab x y z ta tb tc
    have conv (a : ℤ) (e : (8:ZMod 16)*a=0) : 2∣a.natAbs := by
      have k := (ZMod.intCast_zmod_eq_zero_iff_dvd (8*a) 16).mp (by push_cast; exact e)
      apply Int.natCast_dvd.mp
      omega
    have contra := Nat.dvd_gcd (conv x tx) (Nat.dvd_gcd (conv y ty) (conv z tz))
    rw [primitive] at contra
    exact (by decide : ¬(2:ℕ)∣1) contra
  obtain ⟨u,v,hu,hv,e⟩ := exists_dvd_and_dvd_of_dvd_mul full
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hu
  have small : i≤3 := by
    by_contra! hi
    exact even (e ▸ (show 16∣2^i from pow_dvd_pow 2 hi).trans (dvd_mul_right ..))
  rw [e]
  exact Nat.mul_dvd_mul (show 2^i∣8 from pow_dvd_pow 2 small) hv

/-- Every positive common divisor of the three radicands at 114 divides 7³·13. -/
theorem common_divisor {x y z : ℤ} {m : ℕ} (target : x^3+y^3+z^3=114)
    (ha : (m:ℤ)∣rad 114 (x+y)) (hb : (m:ℤ)∣rad 114 (y+z))
    (hc : (m:ℤ)∣rad 114 (z+x)) : m∣4459 := by
  have h := divisor_times_pair_gcd target ha hb hc
  rw [pair_gcd target] at h
  have full : m∣6*4459 := by simpa using h
  have two : ¬2∣m := by
    intro hm
    have obs (a : ℤ) (q : (m:ℤ)∣rad 114 a) : (a:ZMod 2)=0 := by
      have q2 : (2:ℤ)∣rad 114 a := (by exact_mod_cast hm : (2:ℤ)∣m).trans q
      have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr q2
      have k : ∀ v:ZMod 2, v*(v^3-456)=0 → v=0 := by decide
      exact k a (by simpa [rad] using e)
    have e1 := obs _ ha
    have e2 := obs _ hb
    have e3 := obs _ hc
    push_cast at e1 e2 e3
    have even (a b : ℤ) (e : (a:ZMod 2)+b=0) : 2∣a+b :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by push_cast; exact e)
    have gcd2 := Nat.dvd_gcd (Int.natCast_dvd.mp (even x y e1))
      (Nat.dvd_gcd (Int.natCast_dvd.mp (even y z e2)) (Int.natCast_dvd.mp (even z x e3)))
    rw [pair_gcd target] at gcd2
    exact (by decide : ¬(2:ℕ)∣1) gcd2
  have three : ¬3∣m := by
    intro hm
    have q3 : (3:ℤ)∣rad 114 (x+y) := (by exact_mod_cast hm : (3:ℤ)∣m).trans ha
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr q3
    have check : ∀ x y z : ZMod 9, x^3+y^3+z^3=114 → 3*(x+y)≠0 := by decide
    have eq9 := congrArg (fun v:ℤ => (v:ZMod 9)) target
    push_cast at eq9
    have nz := check x y z eq9
    have q : ∀ v:ZMod 3, v*(v^3-456)=0 → v=0 := by decide
    have ez := q (x+y:ℤ) (by simpa [rad] using e)
    have div := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp ez
    obtain ⟨w,hw⟩ := div
    have ee := congrArg (fun v:ℤ => (v:ZMod 9)) hw
    push_cast at ee
    apply nz
    rw [ee,←mul_assoc,show (3:ZMod 9)*3=0 by decide,zero_mul]
  have cop : m.Coprime (2*3) := Nat.coprime_mul_iff_right.mpr
    ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr two).symm,
     (Nat.prime_three.coprime_iff_not_dvd.mpr three).symm⟩
  exact cop.dvd_of_dvd_mul_left full

#print axioms coordinate_power
#print axioms divisor_times_pair_gcd
#print axioms primitive_common_divisor
#print axioms common_divisor
end ThreeCubesResearch.CommonRadicand
