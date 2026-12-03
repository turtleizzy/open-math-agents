import TotalSumLocalProgression

/-! The discriminant pencil for the complementary pair sums of an integer total. -/
namespace ThreeCubesResearch.FixedTotalCubicDiscriminants

variable {R : Type*} [CommRing R]

def pencil (u k w t : R) : R := t^3-u*t^2+w*t-k

def disc (u k w : R) : R := u^2*w^2-4*w^3-4*u^3*k-27*k^2+18*u*k*w

theorem roots (a b c t : R) :
    pencil (a+b+c) (a*b*c) (a*b+b*c+c*a) t=(t-a)*(t-b)*(t-c) := by
  unfold pencil; ring

theorem vandermonde (a b c : R) :
    disc (a+b+c) (a*b*c) (a*b+b*c+c*a)=((a-b)*(b-c)*(c-a))^2 := by
  unfold disc; ring

theorem trace_level (s a b : R) :
    (s-a)^3+(s-b)^3+(s-(2*s-a-b))^3=s^3-3*a*b*(2*s-a-b) := by ring

theorem critical_value (u k a : R) :
    pencil u k (2*u*a-3*a^2) a= -(2*a^3-u*a^2+k) ∧
    disc u k (2*u*a-3*a^2)=
      -(2*a^3-u*a^2+k)*(-54*a^3+81*a^2*u-36*a*u^2+27*k+4*u^3) := by
  constructor <;> simp only [pencil, disc] <;> ring

theorem triple_root {u k a : R} (sum : u=3*a) (product : k=a^3) :
    u^3-27*k=0 := by rw [sum,product]; ring

theorem bad_prime_constant {s n k : R} (hk : 3*k=s^3-n) :
    (2*s)^3-27*k=9*n-s^3 := by linear_combination -9*hk

/-- The discriminant, in the coefficient variable, of the discriminant cubic. -/
theorem separability_constant (u k : R) :
    let a : R := -4
    let b := u^2
    let c := 18*u*k
    let d := -4*u^3*k-27*k^2
    b^2*c^2-4*a*c^3-4*b^3*d-27*a^2*d^2+18*a*b*c*d=16*k*(u^3-27*k)^3 := by
  dsimp; ring

theorem divisor_of_root {u k w t : ℤ} (h : pencil u k w t=0) :
    t ∣ k := ⟨t^2-u*t+w, by unfold pencil at h; linear_combination -h⟩

theorem single_parameter {u k w v t : ℤ} (ht : t≠0)
    (h : pencil u k w t=0) (g : pencil u k v t=0) : w=v := by
  apply mul_right_cancel₀ ht
  unfold pencil at h g
  linear_combination h-g

theorem discriminant_from_triple {s n k x y z : R} [IsDomain R] [CharZero R]
    (hk : 3*k=s^3-n) (hs : x+y+z=s) (hn : x^3+y^3+z^3=n) :
    ∃ w v : R, disc (2*s) k w=v^2 := by
  subst s
  let a := x+y
  let b := y+z
  let c := z+x
  have prod : a*b*c=k := by
    apply mul_left_cancel₀ (show (3:R)≠0 by norm_num)
    dsimp [a,b,c]; linear_combination -hk-hn
  have sm : a+b+c=2*(x+y+z) := by dsimp [a,b,c]; ring
  exact ⟨a*b+b*c+c*a,(a-b)*(b-c)*(c-a),by rw [← sm,← prod]; exact vandermonde _ _ _⟩

/-- The same discriminant pencil has an integral point at every prime. -/
theorem local_square_progression (n : ℤ) (h₄ : n%9≠4) (h₅ : n%9≠5) :
    ∃ s₀ : ℤ, ∀ s k : ℤ, 1890∣s-s₀ → 3*k=s^3-n →
      ∀ (p : ℕ) [Fact p.Prime], ∃ w v : ℤ_[p], disc (2*(s:ℤ_[p])) (k:ℤ_[p]) w=v^2 := by
  obtain ⟨s₀,all⟩ := TotalSumLocalProgression.all_places n h₄ h₅
  refine ⟨s₀,?_⟩
  intro s k hs hk p hp
  obtain ⟨x,y,z,sum,lev⟩ := all s hs p
  exact discriminant_from_triple (by exact_mod_cast hk) sum lev

end ThreeCubesResearch.FixedTotalCubicDiscriminants
