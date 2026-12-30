import Dec29FXUnitaryNorm

/-! From one norm generator and its evaluation congruence to an
integral special-determinant unitary conjugator. -/

namespace ThreeCubesResearch.FX.Unitary

open NormGrid Matrix

variable {R : Type*} [CommRing R] [StarRing R]
variable {w x n b e ε : R} {h : Vec R}

def bar (a : Vec R) : Vec R := ⟨star a.r,star a.s,star a.t⟩

theorem bar_bar (a : Vec R) : bar (bar a)=a := by simp [bar]

theorem bar_norm (sn : star n=n) (a : Vec R) : N n (bar a)=star (N n a) := by
  simp only [N,bar,star_sub,star_add,star_mul,star_pow,sn,star_ofNat]
  ring

theorem bar_eval (z : R) (a : Vec R) : ev (star z) (bar a)=star (ev z a) := by
  simp only [ev,bar,star_add,star_mul,star_pow]
  ring

theorem bar_mul (sn : star n=n) (a d : Vec R) :
    bar (mul n a d)=mul n (bar a) (bar d) := by
  apply Vec.ext <;> simp only [mul,bar,star_mul,star_add,sn] <;> ring

theorem bar_adj (sn : star n=n) (a : Vec R) :
    bar (adj n a)=adj n (bar a) := by
  apply Vec.ext <;> simp only [adj,bar,star_mul,star_sub,star_pow,sn] <;> ring

theorem bar_block (sn : star n=n) (ε : R) (h : Vec R) :
    bar (block n ε h (bar h))=block n (star ε) (bar h) h := by
  have a (d : Vec R) : bar (sc ε d)=sc (star ε) (bar d) := by
    apply Vec.ext <;> simp only [sc,bar,star_mul] <;> ring
  rw [block,a,bar_mul sn,bar_adj sn,bar_bar,block]

theorem star_C (sn : star n=n) (a : Vec R) : (C n a)ᴴ=(C n (bar a))ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [C,bar,sn]

theorem star_P (sx : star x=x) (w b : R) :
    (P w (star w) x b (star b))ᴴ = (P (star w) w x (star b) b)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P,sx]

omit [StarRing R] in
theorem cancel {a : R} [IsDomain R] (ha : a≠0) {U V : Mat R}
    (u : a • U=a • V) : U=V := by
  ext i j
  exact mul_left_cancel₀ ha (congrArg (fun t : Mat R => t i j) u)

theorem principal [IsDomain R] (s : w+star w+1=0) (p : w*star w=1)
    (sn : star n=n) (sx : star x=x)
    (eq : x^3+e*b*star b=n)
    (u : ε*star ε=1) (l : ε*star (N n h)=b) (nb : b≠0)
    (cop : IsCoprime b (star b)) (hh : star b ∣ ev (star w*x) h) :
    ∃ A : Mat R, A*X n=M w (star w) x b (star b) e*A ∧
      Aᴴ*J*A=J ∧ A.det=ε^2 := by
  have hd : b ∣ ev (w*x) (bar h) := by
    obtain ⟨a,r⟩ := hh
    refine ⟨star a,?_⟩
    have t := congrArg star r
    rw [←bar_eval,star_mul,star_star,sx,star_mul,star_star] at t
    rw [_root_.mul_comm w x,t,_root_.mul_comm]
  have l' : ε*N n (bar h)=b := by rw [bar_norm sn,l]
  have r' : star ε*N n h=star b := by
    rw [←l,star_mul,star_star,_root_.mul_comm]
  let Y := P w (star w) x b (star b)*C n (block n ε h (bar h))
  let m := b*star b
  have hY (i j : Fin 3) : m ∣ Y i j := divisible s p eq cop hh hd ε i j
  choose f hf using hY
  let A : Mat R := Matrix.of f
  have eA : Y=m • A := by ext i j; exact hf i j
  have mn : m≠0 := mul_ne_zero nb (star_ne_zero.mpr nb)
  refine ⟨A,cancel mn ?_,cancel (pow_ne_zero 2 mn) ?_,
    mul_left_cancel₀ (pow_ne_zero 3 mn) ?_⟩
  · rw [←Matrix.smul_mul,←Matrix.mul_smul,←eA]
    exact clear_conj s p eq _
  · have g : Yᴴ*J*Y=m^2 • J := by
      unfold Y
      rw [conjTranspose_mul,star_C sn,bar_block sn,star_P sx,←transpose_mul]
      exact clear_pair s p l' r'
    have st : star m=m := by simp [m,_root_.mul_comm]
    rw [eA,conjTranspose_smul,st,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,←sq] at g
    exact g
  · have g : Y.det=m^3*ε^2 := clear_det u l' r'
    rw [eA,det_smul,Fintype.card_fin] at g
    exact g

#print axioms bar_block
#print axioms star_P
#print axioms principal

end ThreeCubesResearch.FX.Unitary
