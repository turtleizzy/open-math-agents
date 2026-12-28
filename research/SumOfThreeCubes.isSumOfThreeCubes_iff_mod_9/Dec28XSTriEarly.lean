import Dec28XSTriFiniteClass

/-! For the entire residue class 3 modulo 9 every nontrivial move
before the requested precision must be a common shift. Such a move
forces 12 modulo 27. -/
namespace ThreeCubesResearch.XS.Tri.Early

open Six

theorem signs {x y z n : ℤ} (hn : 9∣n-3) (eq : 9∣x^3+y^3+z^3-n) :
    3∣x-1 ∧ 3∣y-1 ∧ 3∣z-1 := by
  obtain ⟨a,p,q,u⟩ := cubic_residue x
  obtain ⟨b,s,t,v⟩ := cubic_residue y
  obtain ⟨c,e,f,w⟩ := cubic_residue z
  have := mod_three x
  have := mod_three y
  have := mod_three z
  omega

theorem directions {x y z a b c : ℤ} (ha : |a|≤1) (hb : |b|≤1) (hc : |c|≤1)
    (hx : 3∣x-1) (hy : 3∣y-1) (hz : 3∣z-1) (g : 3∣a*x^2+b*y^2+c*z^2) :
    (b=a ∧ c=a) ∨ (a≠0 ∧ b= -a ∧ c=0) ∨ (b≠0 ∧ c= -b ∧ a=0) ∨
      (c≠0 ∧ a= -c ∧ b=0) := by
  have u (p : ℤ) {w : ℤ} (h : 3∣w-1) : 3∣p*w^2-p := by
    convert! dvd_mul_of_dvd_right (unit_sq (by omega : ¬3∣w)) p using 1
    ring
  have d : 3∣a+b+c := by
    have := u a hx
    have := u b hy
    have := u c hz
    omega
  clear * - ha hb hc d
  rw [abs_le] at ha hb hc
  rcases (by omega : a+b+c=0 ∨ a+b+c=3 ∨ a+b+c= -3) with e|e|e
  · rcases (by omega : a=0 ∨ b=0 ∨ c=0) with h|h|h <;> omega
  · omega
  · omega

theorem nine_square {x : ℤ} (h : 3∣x-1) : 9∣x^2-2*x+1 := by
  obtain ⟨a,e⟩ := h
  exact ⟨a^2,by rw [show x=3*a+1 by omega]; ring⟩

theorem common_class {n x y z : ℤ} (hx : 3∣x-1) (hy : 3∣y-1) (hz : 3∣z-1)
    (eq : 27∣x^3+y^3+z^3-n) (g : 9∣x^2+y^2+z^2) :
    27∣n-12 ∧ 9∣x+y+z-6 := by
  have := nine_square hx
  have := nine_square hy
  have := nine_square hz
  have := cube_trunc hx
  have := cube_trunc hy
  have := cube_trunc hz
  omega

variable {n : ℤ} {x y z : Ternary} {j J r : ℕ}

def Good (x y z : Ternary) (n : ℤ) (r j : ℕ) : Prop :=
  (3:ℤ)^(j+(r+1))∣x.val j^3+y.val j^3+z.val j^3-n

theorem Good.rotate (h : Good x y z n r j) : Good y z x n r j := by
  unfold Good at *
  convert! h using 1
  ring

theorem Good.ordinary (h : Good x y z n r j) (k : Good x y z n r (j+1))
    (hn : 9∣n-3) (hj : 2≤j) (hr : 2≤r) :
    (y.step j=x.step j ∧ z.step j=x.step j) ∨
    (x.step j≠0 ∧ y.step j= -x.step j ∧ z.step j=0) ∨
    (y.step j≠0 ∧ z.step j= -y.step j ∧ x.step j=0) ∨
    (z.step j≠0 ∧ x.step j= -z.step j ∧ y.step j=0) := by
  unfold Good at h k
  rw [x.next,y.next,z.next] at k
  have g := step_factor (by omega : 1≤j) (by omega)
    ((pow_dvd_pow (3:ℤ) (by omega : j+(1+1)≤j+(r+1))).trans h)
    ((pow_dvd_pow (3:ℤ) (by omega : j+1+(1+1)≤j+1+(r+1))).trans k)
  obtain ⟨a,b,c⟩ := signs hn (x:=x.val j) (y:=y.val j) (z:=z.val j)
    ((pow_dvd_pow (3:ℤ) (by omega : 2≤j+(r+1))).trans h)
  exact directions (x.short j) (y.short j) (z.short j) a b c g

theorem Good.exchange (h : Good x y z n r j) (k : Good x y z n r (j+1))
    (hn : 9∣n-3) (hj : 2≤j) (a : x.step j≠0) (b : y.step j= -x.step j) (c : z.step j=0) :
    r≤j ∧ (3:ℤ)^r∣x.val j-y.val j := by
  unfold Good at h k
  obtain ⟨p,q,_⟩ := signs hn (x:=x.val j) (y:=y.val j) (z:=z.val j)
    ((pow_dvd_pow (3:ℤ) (by omega : 2≤j+(r+1))).trans h)
  rw [x.next,y.next,z.next] at k
  exact Six.exchange (x.centered j) (y.centered j) (x.short j) a (by omega) h
    (by simpa [b,c] using k)

theorem Good.early (h : Good x y z n r j) (k : Good x y z n r (j+1))
    (hn : 9∣n-3) (hj : 2≤j) (hr : j<r) :
    y.step j=x.step j ∧ z.step j=x.step j := by
  rcases h.ordinary k hn hj (by omega) with p|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · exact p
  · exact ((not_le.mpr hr) (h.exchange k hn hj a b c).1).elim
  · exact ((not_le.mpr hr) (h.rotate.exchange k.rotate hn hj a b c).1).elim
  · exact ((not_le.mpr hr) (h.rotate.rotate.exchange k.rotate.rotate hn hj a b c).1).elim

#print axioms directions
#print axioms common_class
#print axioms Good.early
end ThreeCubesResearch.XS.Tri.Early
