import Dec28XSProgression

/-! Sharpness up to order √J on the distinct odd centered branch. -/
namespace ThreeCubesResearch.XS
namespace Branch

theorem attain {m L J r : ℕ} {n q s b : ℤ} (hn : n<0) (ho : n%2=1)
    (hL : 2 ≤ L) (hq : q=(2:ℤ)^L) (hs : s=(2:ℤ)^r) (hb : 2*b=s) (be : 2 ∣ b)
    (hJ : 2 ≤ J) (pow : (2:ℤ)^(J+1)=4*q^m) (div : q^m ∣ q^2*s)
    (height : 2^m*(9*s+2*q*s*m) ≤ q^m) :
    Opposite n (J+1) (r+1) := by
  obtain ⟨z,u,hz,bz,zo,hu,eq⟩ := start ho hs hb
  obtain ⟨d,st⟩ := progression hq hL div pow hJ hu zo
  have sp : 0<s := by rw [hs]; positivity
  have qp : 0<q := by rw [hq]; positivity
  have large : ∃ i ≤ m, 9*s+2*q*s*m ≤ |(d i).val J| := by
    by_contra! h
    have bnd := Differences.bound m (fun i => (d i).val J) h
    obtain ⟨v,hv,ov⟩ := st
    specialize ov trivial
    rw [hv] at bnd
    have h' := mul_ne_zero (pow_ne_zero m qp.ne') (show v≠0 by omega)
    exact (not_le.mpr (bnd.trans_le height)) (Int.le_of_dvd (abs_pos.mpr h')
      ((dvd_abs ..).mpr (dvd_mul_right _ _)))
  obtain ⟨i,im,di⟩ := large
  have zi : 0 ≤ bump z s q i := by unfold bump; positivity
  have iodd : bump z s q i%2=1 := by
    rw [bump, show 2*q*s*i=2*(q*s*i) by ring]
    omega
  refine tower (d i) hn (by omega) be zi iodd hJ (hb.trans hs)
    (by rw [←hs]; exact next_eq eq q i) ?_
  have h : 2*q*s*i ≤ 2*q*s*m := mul_le_mul_of_nonneg_left (by exact_mod_cast im)
    (by positivity)
  unfold bump
  omega

theorem growth (m : ℕ) (hm : 8 ≤ m) : (8:ℤ)*m+9 ≤ 2^m := by
  induction m,hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [pow_succ]; push_cast; omega

theorem size {m : ℕ} {q s : ℤ} (hm : 8 ≤ m) (sp : 0<s)
    (hq : q=(2:ℤ)^(2*m+2)) (pow : q^m=(2^m)^4*s) :
    2^m*(9*s+2*q*s*m) ≤ q^m := by
  let P := (2:ℤ)^m
  have g : 8*(m:ℤ)+9 ≤ P := growth m hm
  have p : 1 ≤ P := by omega
  have e : q=4*P^2 := by
    dsimp only [P]
    rw [hq,pow_add,Nat.mul_comm 2 m,pow_mul]
    ring
  rw [pow,e]
  have w := mul_le_mul_of_nonneg_left g (show 0 ≤ P^2 by positivity)
  have g' : 9+8*P^2*m ≤ P^3 := by
    nlinarith [one_le_pow₀ p (n:=2)]
  have h := mul_le_mul_of_nonneg_right g' (show 0 ≤ P*s by positivity)
  change P*(9*s+2*(4*P^2)*s*m) ≤ P^4*s
  linear_combination h

theorem near_negative {n : ℤ} (hn : n<0) (ho : n%2=1) (m : ℕ) (hm : 8 ≤ m) :
    Opposite n (2*m^2+2*m+2) (2*m^2-2*m+1) := by
  let L := 2*m+2
  let J := 2*m^2+2*m+1
  let r := 2*m^2-2*m
  let q := (2:ℤ)^L
  let s := (2:ℤ)^r
  let b := (2:ℤ)^(r-1)
  have pos : 2 ≤ r := by dsimp only [r]; apply Nat.le_sub_of_add_le; nlinarith
  have hb : 2*b=s := by
    dsimp only [b,s]
    rw [←pow_succ',Nat.sub_add_cancel (by omega)]
  have be : 2 ∣ b := dvd_pow_self _ (by omega)
  have he : L*m=4*m+r := by
    dsimp only [L,r]
    have t : 2*m ≤ 2*m^2 := by nlinarith
    rw [show (2*m+2)*m=2*m+2*m^2 by ring]
    omega
  have pow : q^m=(2^m)^4*s := by
    dsimp only [q,s]
    rw [←pow_mul,←pow_mul,←pow_add,he,Nat.mul_comm 4 m]
  have hj : (2:ℤ)^(J+1)=4*q^m := by
    dsimp only [J,q,L]
    rw [←pow_mul,show 2*m^2+2*m+1+1=(2*m+2)*m+2 by ring,pow_add]
    ring
  have div : q^m ∣ q^2*s := by
    refine ⟨16,?_⟩
    rw [pow]
    dsimp only [q,L]
    rw [pow_add,Nat.mul_comm 2 m,pow_mul]
    ring
  exact attain hn ho (show 2≤L by dsimp [L]; omega) rfl (show s=(2:ℤ)^r from rfl)
    hb be (show 2≤J by dsimp [J]; omega) hj div (size hm (by dsimp [s]; positivity) rfl pow)

theorem near (n : ℤ) (ho : n%2=1) (m : ℕ) (hm : 8 ≤ m) :
    Opposite n (2*m^2+2*m+2) (2*m^2-2*m+1) := by
  by_cases hn : n<0
  · exact near_negative hn ho m hm
  · simpa using (near_negative (show -n<0 by omega) (by omega) m hm).neg

#print axioms near
end Branch
end ThreeCubesResearch.XS
