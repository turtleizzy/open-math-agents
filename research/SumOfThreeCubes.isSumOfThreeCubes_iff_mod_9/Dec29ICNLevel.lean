import Dec29ICNJoint

/-! From a supply of residue generators to terminal seeds and divisibilities. -/
namespace ThreeCubesResearch.ICN

abbrev Mark (k : ℕ) := ZMod (3^(k+1))
def lev (p : ℤ) (j : ℕ) := p^expN j
def rate (p : ℤ) (j : ℕ) := p^expH j

variable {p x y a b : ℤ} {j k : ℕ}

theorem lev_base (p : ℤ) : lev p 0=p ∧ rate p 0=1 := by
  simp [lev,rate,show expN 0=1 by decide,show expH 0=0 by decide]

theorem lev_move (p : ℤ) (j : ℕ) :
    lev p (j+1)=lev p j*rate p j ∧
    rate p (j+1)=lev p (j+1)*rate p j := by
  unfold lev rate
  rw [(exponent_step j).1,(exponent_step j).2,pow_add,pow_add,pow_mul,pow_two,mul_pow]
  exact ⟨rfl,(mul_assoc _ _ _).symm⟩

theorem lev_push (p : ℤ) (j : ℕ) :
    lev p (j+1+1)=lev p (j+1)^2*rate p j := by
  rw [(lev_move p (j+1)).1,(lev_move p j).2,pow_two,mul_assoc]

theorem lev_grows (hp : 2≤p) (j : ℕ) : p≤lev p j ∧ (j:ℤ)<rate p j := by
  induction j with
  | zero => rw [(lev_base p).1,(lev_base p).2];norm_num
  | succ j ih =>
    have l : p≤lev p (j+1) := by
      rw [(lev_move p j).1]
      exact ih.1.trans (le_mul_of_one_le_right (by have := ih.1;omega)
        (by have := ih.2;omega))
    refine ⟨l,?_⟩
    rw [(lev_move p j).2,Nat.cast_succ]
    have h := ih.2
    nlinarith

theorem lev_three (hp : (3:ℤ)∣p) (j : ℕ) : (3:ℤ)∣lev p j := by
  apply dvd_pow hp
  have := tau_growth j
  unfold expN
  omega

/-- The remaining prime supply input.
The two marks are fixed before the finite set of primes is chosen. -/
def Ample (p : ℤ) (k : ℕ) (a b : Mark k) : Prop :=
  ∃ s : Finset ℕ, Allowed p s ∧ ∀ A : ℕ → ℕ,
    ∃ y : ℤ, 1 < y ∧ IsCoprime p y ∧ (y:Mark k)=b ∧
      (∀ r ∈ s, (r:ℤ)^(A r)∣p^2+y^3) ∧
      ∃ K : ℕ, ∀ u : ℤ, IsCoprime u y →
        ∃ x : ℤ, x ∣ (∏ r ∈ s, (r:ℤ)^K) ∧ y ∣ x^3+u ∧ (x:Mark k)=a

structure Terminal (p : ℤ) (k j : ℕ) (a b : Mark k) (x y : ℤ) : Prop where
  adj : Adj (lev p (j+1)) (lev p (j+1+1)) x y
  nz : x≠0
  pos : 1 < y
  left : (x:Mark k)=a
  right : (y:Mark k)=b
  large : (y+1)*(|x|^3+1) < (j:ℤ)

theorem convert_coprime (v : IsCoprime a y) (e : y∣x^3+a) : IsCoprime x y := by
  obtain ⟨j,hj⟩ := e
  obtain ⟨k,l,u⟩ := v
  exact ⟨-k*x^2,k*j+l,by linear_combination u-k*hj⟩

theorem Ample.terminal {a b : Mark k} (v : Ample p k a b) (hp : 2≤p)
    (D B : ℕ) (hd : 0 < D) :
    ∃ j x y, D∣j ∧ B<j ∧ Terminal p k j a b x y := by
  obtain ⟨s,hs,h⟩ := v
  obtain ⟨U,hu,w⟩ := common_period hp hs
  let L := U*D
  have lu : 0 < L := mul_pos hu hd
  have m := w L lu (dvd_mul_right _ _)
  choose! A f using m
  obtain ⟨y,y1,cp,mb,div,K,E⟩ := h A
  have l : Liftable (highCoef p L) s (y^3) := by
    intro r g
    refine ⟨A r,f r g,?_⟩
    simpa [highCoef,show expN 2=2 by decide] using div r g
  let Q := ∏ r ∈ s, (r:ℤ)^K
  have qp : 0<Q := by
    unfold Q
    exact Finset.prod_pos (fun r g => by have := (hs r g).2.1;positivity)
  let Z := (y+1)*(Q^3+1)
  obtain ⟨t,tb,tv⟩ := l.product K (B+Z.toNat+1)
  let j := L*t
  have tj : t ≤ j := le_mul_of_one_le_left (Nat.zero_le _) lu
  obtain ⟨x,xq,d,ma⟩ := E (lev p (j+1)) cp.pow_left
  have x0 : x≠0 := by
    intro e
    rw [e,zero_dvd_iff] at xq
    exact qp.ne' xq
  have q : |x| ≤ Q := Int.le_of_dvd qp (by simpa using xq)
  refine ⟨j,x,y,dvd_trans (dvd_mul_left _ _) (dvd_mul_right _ _),by omega,
    ⟨convert_coprime cp.pow_left d,d,?_⟩,x0,y1,ma,mb,?_⟩
  · rw [add_comm,show lev p (j+1+1)=highCoef p L t by
      unfold lev highCoef j;rw [show L*t+1+1=2+L*t by omega]]
    exact dvd_trans xq tv
  have z : (y+1)*(|x|^3+1) ≤ Z := by
    unfold Z
    have : 0 < y := by omega
    gcongr
  omega

#print axioms Ample.terminal
end ThreeCubesResearch.ICN
