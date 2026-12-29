import Dec29ICNMatrix

/-! Growth of denominators and matrix entries for the forward exchanges. -/
namespace ThreeCubesResearch.ICN
variable {I : Type*} [Fintype I] [DecidableEq I]
  {m : ℕ} {w : I → ZMod m} {k B x y z t h : ℤ} {p q r s : ℕ}

structure Bases (I : Type*) [Fintype I] (k B : ℤ) : Prop where
  one : 1 ≤ k
  square : k^2 ≤ B
  dim : 2 * Fintype.card I ≤ B

omit [DecidableEq I] in
theorem Bases.pos (a : Bases I k B) : 1 ≤ B := by nlinarith [a.one,a.square]

omit [DecidableEq I] in
theorem Bases.le (a : Bases I k B) : k ≤ B := by nlinarith [a.one,a.square]

def Scale (k B : ℤ) (w : I → ZMod m) (q : ℕ) (x : ℤ) : Prop :=
  ∃ M : Matrix I I ℤ, Fits w (k^q*x) M ∧ Cap (B^(q-1)) M

theorem Scale.product (a : Scale k B w p x) (b : Scale k B w q y)
    (e : Bases I k B) (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : p+q ≤ r)
    (hh : |h| ≤ k^(r-(p+q))) :
    ∃ M : Matrix I I ℤ, Fits w (k^r*(h*(x*y))) M ∧
      Cap (Fintype.card I * B^(r-2)) M := by
  obtain ⟨M,u,a⟩ := a
  obtain ⟨N,v,b⟩ := b
  set d := r-(p+q)
  have hd : r=d+(p+q) := by omega
  have hk : 0 ≤ k := by linarith [e.one]
  have hB : 0 ≤ B := by linarith [e.pos]
  have f : k^r*(h*(x*y))=(k^d*h)*(k^p*x*(k^q*y)) := by
    rw [hd,pow_add,pow_add]; ring
  have g : |k^d*h| ≤ B^d := by
    rw [abs_mul,abs_pow,abs_of_nonneg hk]
    calc
      _ ≤ k^d * k^d := mul_le_mul_of_nonneg_left hh (pow_nonneg hk _)
      _ = (k^2)^d := by rw [←sq,←pow_mul,←pow_mul,Nat.mul_comm]
      _ ≤ B^d := pow_le_pow_left₀ (sq_nonneg _) e.square d
  rw [f]
  refine ⟨_,(u.mul v).smul _,((a.mul b).smul _).mono ?_⟩
  apply le_trans (mul_le_mul_of_nonneg_right g (by positivity))
  rw [show r-2=d+(p-1+(q-1)) by omega,pow_add,pow_add]
  exact le_of_eq (by ring)

omit [DecidableEq I] in
theorem Bases.card_bound (e : Bases I k B) (hr : 2 ≤ r) :
    (Fintype.card I:ℤ) * B^(r-2) + Fintype.card I * B^(r-2) ≤ B^(r-1) := by
  have hB : 0 ≤ B := by linarith [e.pos]
  rw [←add_mul,←two_mul,show r-1=(r-2)+1 by omega,pow_succ']
  exact mul_le_mul_of_nonneg_right e.dim (pow_nonneg hB _)

theorem Scale.mul (a : Scale k B w p x) (b : Scale k B w q y)
    (e : Bases I k B) (hp : 1 ≤ p) (hq : 1 ≤ q) : Scale k B w (p+q) (x*y) := by
  obtain ⟨M,u,c⟩ := a.product (h:=1) b e hp hq (le_refl _) (by simp)
  rw [one_mul] at u
  have hB : 0 ≤ B := by linarith [e.pos]
  exact ⟨M,u,c.mono ((le_add_of_nonneg_right (by positivity)).trans
    (e.card_bound (r:=p+q) (by omega)))⟩

theorem Scale.exchange (a : Scale k B w p x) (b : Scale k B w q y)
    (c : Scale k B w r z) (d : Scale k B w s t) (e : Bases I k B)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hdeg : r+s ≤ p+q) (hh : |h| ≤ k^(p+q-(r+s))) :
    Scale k B w (p+q) (x*y-h*(z*t)) := by
  obtain ⟨M,u,cm⟩ := a.product (h:=1) b e hp hq (le_refl _) (by simp)
  obtain ⟨N,v,cn⟩ := c.product d e hr hs hdeg hh
  rw [one_mul] at u
  rw [Scale,mul_sub]
  exact ⟨_,u.sub v,(cm.sub cn).mono (e.card_bound (by omega))⟩

theorem Scale.final_bound (a : Scale k B w q x) (e : Bases I k B)
    (hq : 1 ≤ q) {i : I} (hw : w i = 1) (hx : B^q < |x|) :
    (m:ℤ) ≤ (Fintype.card I).factorial * (2*|x|^2)^Fintype.card I := by
  obtain ⟨M,u,c⟩ := a
  have hB : 0 ≤ B := by linarith [e.pos]
  have hk : 0 ≤ k := by linarith [e.one]
  have hq' : B^(q-1) ≤ B^q := pow_le_pow_right₀ e.pos (by omega)
  have t : Fintype.card I * B^(q-1) < |k^q*x| := by
    rw [abs_mul,abs_pow,abs_of_nonneg hk]
    calc
      _ ≤ B * B^(q-1) := mul_le_mul_of_nonneg_right (by linarith [e.dim]) (pow_nonneg hB _)
      _ = B^q := by rw [←pow_succ',Nat.sub_add_cancel hq]
      _ < |x| := hx
      _ ≤ k^q*|x| := le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ e.one)
  apply le_trans (u.bound hw c t)
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
  apply pow_le_pow_left₀ (by positivity)
  rw [abs_mul,abs_pow,abs_of_nonneg hk]
  have s := (pow_le_pow_left₀ hk e.le q).trans hx.le
  have x1 := (one_le_pow₀ e.pos).trans hx.le
  nlinarith [abs_nonneg x,mul_le_mul_of_nonneg_right s (abs_nonneg x)]

#print axioms Scale.exchange
#print axioms Scale.final_bound
end ThreeCubesResearch.ICN
