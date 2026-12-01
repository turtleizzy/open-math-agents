import Mathlib
namespace A167485

private lemma scale_exp : ∀ h : ℕ, 128 ≤ h → 262144*h^3 ≤ 2^(h/2) := by
  intro h
  induction h using Nat.strong_induction_on with
  | h h ih =>
    intro hh
    by_cases small : h ≤ 129
    · interval_cases h <;> norm_num
    have hh' : 128 ≤ h-2 := by omega
    have prev := ih (h-2) (by omega) hh'
    have hstep : h=h-2+2 := by omega
    have hexp : h/2=(h-2)/2+1 := by omega
    let k:=h-2
    change 262144*k^3 ≤ 2^((h-2)/2) at prev
    have hlin : h=k+2 := hstep
    have hk : 128 ≤ k := hh'
    have hc : (k+2)^3 ≤ 2*k^3 := by
      nlinarith [Nat.zero_le ((k-8)*k^2), show k-8+8=k by omega,
        Nat.mul_le_mul_right (k^2) (show 8 ≤ k by omega),
        Nat.mul_le_mul_right k (show 128 ≤ k by omega)]
    calc
      262144*h^3 = 262144*(k+2)^3 := by rw [← hlin]
      _ ≤ 262144*(2*k^3) := Nat.mul_le_mul_left _ hc
      _ ≤ 2^((h-2)/2)*2 := by omega
      _ = _ := by rw [hexp, pow_succ 2]

theorem scale_bounds (h d : ℕ) (hh : 128 ≤ h) (_hd : 0<d) (hu : d≤32*h) :
    let X:=2^h
    let K:=X/(1024*h^2)
    let J:=4*2^(h/2)
    let T:=2^(h+h/2)
    0<K ∧ d≤X/(4*h) ∧ 2*K+d + d*(X/d/K+1)*(2*J) ≤ X/(4*h) ∧
      4*X ≤ J^2 ∧ T < (X/(4*h)+1)^2 ∧ 5*X*(2*(h+h/2)) ≤ T ∧ 2*d ≤ X := by
  dsimp only
  let X:=2^h
  let R:=2^(h/2)
  let Z:=1024*h^2
  let K:=X/Z
  change 0<K ∧ d≤X/(4*h) ∧ 2*K+d+d*(X/d/K+1)*(2*(4*R))≤X/(4*h) ∧
    4*X≤(4*R)^2 ∧ 2^(h+h/2)<(X/(4*h)+1)^2 ∧ 5*X*(2*(h+h/2))≤2^(h+h/2) ∧ 2*d≤X
  have hR : 262144*h^3≤R := scale_exp h hh
  have rpos : 0<R := by dsimp [R]; positivity
  have hp : 0<h := by omega
  have sPos : 0<4*h := by omega
  have h2 : 2*(h/2)≤h := by omega
  have h3 : h≤2*(h/2)+1 := by omega
  have rx : R^2≤X := by simpa [R,X,← pow_mul,Nat.mul_comm] using
    (Nat.pow_le_pow_right (by decide : 0<2) h2)
  have xr : X≤2*R^2 := by
    calc
      X ≤ 2^(2*(h/2)+1) := Nat.pow_le_pow_right (by decide) h3
      _ = 2*R^2 := by rw [pow_succ 2]; dsimp [R]; rw [← pow_mul, Nat.mul_comm 2 (h/2)]; ring
  have hlow : h≤h^2 := by nlinarith [Nat.mul_le_mul_left h hp]
  have hcub : h^2≤h^3 := by nlinarith [Nat.mul_le_mul_left (h^2) hp]
  have rle : R≤R^2 := by nlinarith [Nat.mul_le_mul_left R rpos]
  have hz : 0<Z := by dsimp [Z]; positivity
  have hZ : Z≤X := by dsimp [Z]; omega
  have hK : 0<K := Nat.div_pos hZ hz
  have hden := Nat.div_mul_le_self X Z
  change K*Z≤X at hden
  have large := Nat.lt_mul_div_succ X hz
  change X<Z*(K+1) at large
  have hcap : X ≤ K*(2*Z) := by nlinarith [Nat.mul_le_mul_left Z hK]
  have a1 := Nat.div_mul_le_self (X/d) K
  have a2 := Nat.div_mul_le_self X d
  have aq : d*(X/d/K)*K ≤ X := by
    calc
      _ = ((X/d/K)*K)*d := by ring
      _ ≤ (X/d)*d := Nat.mul_le_mul_right d a1
      _ ≤ _ := a2
  have hbins : d*(X/d/K+1) ≤ 2080*h^2 := by
    have hhq : d*(X/d/K) ≤ 2*Z := by
      exact Nat.le_of_mul_le_mul_right (aq.trans (by simpa [Nat.mul_comm K (2*Z)] using hcap)) hK
    dsimp [Z] at hhq
    nlinarith
  have hroot : 4*h*(4*h*R) ≤ X := by
    calc
      _ = (16*h^2)*R := by ring
      _ ≤ R*R := Nat.mul_le_mul_right R (by omega)
      _ = R^2 := by ring
      _ ≤ _ := rx
  have htop : 2^(h+h/2)=X*R := pow_add ..
  have hkpart : 2*K*(8*h) ≤ X := by
    calc
      _ = K*(16*h) := by ring
      _ ≤ K*Z := Nat.mul_le_mul_left K (by dsimp [Z]; omega)
      _ ≤ _ := hden
  have hdp : d≤32*h^2*R := by
    have : 32*h^2 ≤ 32*h^2*R := by nlinarith [Nat.mul_le_mul_left (32*h^2) rpos]
    omega
  have hbpart : (d+d*(X/d/K+1)*(2*(4*R)))*(8*h)≤X := by
    calc
      _ ≤ (32*h^2*R+2080*h^2*(2*(4*R)))*(8*h) := by gcongr
      _ = (133376*h^3)*R := by ring
      _ ≤ R*R := Nat.mul_le_mul_right R (by omega)
      _ = R^2 := by ring
      _ ≤ _ := rx
  have hwhole : 2*K+d+d*(X/d/K+1)*(2*(4*R))≤X/(4*h) := by
    apply (Nat.le_div_iff_mul_le sPos).mpr
    nlinarith
  refine ⟨hK,by omega,hwhole,by nlinarith,?_,?_,by omega⟩
  · rw [htop]
    have hcompare : 4*h*R ≤ X/(4*h) := by
      apply (Nat.le_div_iff_mul_le sPos).mpr
      rwa [Nat.mul_comm]
    have upper := Nat.lt_mul_div_succ X sPos
    calc
      _ < ((4*h)*(X/(4*h)+1))*R := Nat.mul_lt_mul_of_pos_right upper rpos
      _ = (X/(4*h)+1)*(4*h*R) := by ring
      _ ≤ (X/(4*h)+1)*(X/(4*h)+1) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  · rw [htop]
    calc
      _ = X*(10*(h+h/2)) := by ring
      _ ≤ X*R := Nat.mul_le_mul_left _ (by omega)
end A167485
