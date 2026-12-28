import Dec28TriProduct

/-! The three quadratic divisors have no common prime on primitive inputs. -/
namespace ThreeCubesResearch.ThreeNorms

open Compress

def Q (x y : ℤ) := x^2-x*y+y^2
def R (n x y z : ℤ) := x^3+y^3+z^3-n
def W (x y z : ℤ) := Q x y * Q y z * Q z x

variable {x y z n t : ℤ} {p : ℕ}

theorem divides (x y : ℤ) : Q x y ∣ x^3+y^3 := ⟨x+y,by unfold Q;ring⟩

theorem dyadic : (2:ℤ)∣Q x y → 2∣x ∧ 2∣y := by
  intro h
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h
  unfold Q at e
  push_cast at e
  have u : ∀ a b : ZMod 2, a^2-a*b+b^2=0 → a=0 ∧ b=0 := by decide
  have a := u _ _ e
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp a.1,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp a.2⟩

theorem apart (h : Primitive x y z) : Apart (Q x y) (Q y z) (Q z x) := by
  intro p hp da db dc
  by_cases he : (p:ℤ)∣2
  · have t : p=2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (by exact_mod_cast he)
    subst p
    exact h 2 hp (dyadic da).1 (dyadic da).2 (dyadic db).2
  have a := dvd_trans da (divides x y)
  have b := dvd_trans db (divides y z)
  have c := dvd_trans dc (divides z x)
  have g : (p:ℤ)∣2*x^3 := by
    rw [show 2*x^3=(x^3+y^3)+(z^3+x^3)-(y^3+z^3) by ring]
    exact dvd_sub (dvd_add a c) b
  have pp := Nat.prime_iff_prime_int.mp hp
  have dx := (pp.dvd_or_dvd g).resolve_left he
  exact h p hp (pp.dvd_of_dvd_pow dx)
    (pp.dvd_of_dvd_pow (by simpa using dvd_sub a dx : (p:ℤ)∣y^3))
    (pp.dvd_of_dvd_pow (by simpa using dvd_sub c dx : (p:ℤ)∣z^3))

structure Tests (n x y z : ℤ) : Prop where
  xy : Q x y ∣ z^3-n
  yz : Q y z ∣ x^3-n
  zx : Q z x ∣ y^3-n

theorem Tests.iff_error : Tests n x y z ↔
    Q x y∣R n x y z ∧ Q y z∣R n x y z ∧ Q z x∣R n x y z := by
  have a : R n x y z=z^3-n+(x^3+y^3) := by unfold R;ring
  have b : R n x y z=x^3-n+(y^3+z^3) := by unfold R;ring
  have c : R n x y z=y^3-n+(z^3+x^3) := by unfold R;ring
  constructor
  · intro e
    exact ⟨by rw [a];exact dvd_add e.xy (divides x y),
      by rw [b];exact dvd_add e.yz (divides y z),
      by rw [c];exact dvd_add e.zx (divides z x)⟩
  rintro ⟨u,v,w⟩
  rw [a] at u
  rw [b] at v
  rw [c] at w
  exact ⟨by simpa using dvd_sub u (divides x y), by simpa using dvd_sub v (divides y z),
    by simpa using dvd_sub w (divides z x)⟩

theorem Tests.bound (h : Tests n x y z) (g : Primitive x y z) :
    W x y z ∣ R n x y z ^ 2 := by
  obtain ⟨a,b,c⟩ := iff_error.mp h
  exact product_square (apart g) a b c

#print axioms apart
#print axioms Tests.bound

end ThreeCubesResearch.ThreeNorms
