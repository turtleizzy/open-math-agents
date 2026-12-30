import Dec30QCTunnelVec

/-! A linear relation of bounded size transports the integer values on neighboring scales. -/
namespace ThreeCubesResearch.QC

namespace Tunnel
open Stride DyadicCount Axes
noncomputable section
variable {n D K L H M C R : ℤ} {A U W Z : Vec} {F : ℕ → Vec} {p q X Y B N i j : ℕ}

variable {u v w : Pt} {a b c : ℤ}

def price (p q : ℕ) (K L : ℤ) : ℤ := 2*K*(L*(↑(p*q:ℕ):ℤ))^2

def eqn (u v w : Pt) (a b c : ℤ) :=
  a*u.1+b*v.1=c*w.1 ∧ a*u.2+b*v.2=c*w.2

structure Table (p q : ℕ) (A : Vec) (F : ℕ → Vec) (K L R : ℤ) (N : ℕ)
    (g : ℕ → Pt → ℤ) : Prop where
  pos : 0 < R
  lo : ∀ X, Smooth p q X → N ≤ X → ∀ v, Fits A F L X v → active v →
    (X:ℤ)^3 ≤ R*|g X v|
  hi : ∀ X, Smooth p q X → N ≤ X → ∀ v, Fits A F L X v →
    |g X v| ≤ R*(X:ℤ)^5
  move : ∀ {B X Y}, Span p q B X → Span p q B Y →
    Smooth p q X → Smooth p q Y → N ≤ X → N ≤ Y →
    ∀ {u v w}, Fits A F L X u → Fits A F L X v → Fits A F L Y w →
    ∀ {a b c}, |a| ≤ price p q K L → |b| ≤ price p q K L → |c| ≤ price p q K L →
    eqn u v w a b c → a*g X u+b*g X v=c*g Y w

variable {g : ℕ → Pt → ℤ}

theorem price_pos (pr : Primes p q) (pk : 0 < K) (pl : 0 < L) :
    0 < price p q K L := by
  have := pr.left.pos
  have := pr.right.pos
  unfold price
  positivity

theorem Table.tie (t : Table p q A F K L R N g) (pr : Primes p q)
    (pk : 0 < K) (pl : 0 < L)
    (sx : Span p q B X) (sy : Span p q B Y) (mx : Smooth p q X) (my : Smooth p q Y)
    (nx : N ≤ X) (ny : N ≤ Y) (fx : Fits A F L X v) (fy : Fits A F L Y v) :
    g X v = g Y v := by
  have u := price_pos pr pk pl
  simpa only [one_mul,zero_mul,add_zero] using t.move sx sy mx my nx ny fx fx fy
    (a:=1) (b:=0) (c:=1) (by rw [abs_one]; omega) (by rw [abs_zero]; omega)
    (by rw [abs_one]; omega) (by simp [eqn])

theorem scaled_len (pl : 0 < L) (h : Axes.Span p q B X) (f : Fits A F L X v) :
    len v ≤ L*(↑(p*q:ℕ):ℤ)*(B:ℤ) := by
  apply f.2.trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h.top) pl.le

#print axioms Table.tie

end
end Tunnel

end ThreeCubesResearch.QC
