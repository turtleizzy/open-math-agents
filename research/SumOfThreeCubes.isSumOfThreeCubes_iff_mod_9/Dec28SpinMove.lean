import Dec28SpinTwist

/-! Transporting the three identities through an integral matrix of nonzero determinant. -/
namespace ThreeCubesResearch.Spin
open Matrix Dec26GCMatrix NormGrid

open EisensteinResidual QuadraticAlgebra

theorem matrix_cancel {T X Y : EM} (hd : T.det ≠ 0) (he : T*X=T*Y) : X=Y := by
  have h := congrArg (T.adjugate * ·) he
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul] at h
  ext i j : 1
  exact mul_left_cancel₀ hd (congrFun (congrFun h i) j)

theorem adj_intertwine {V T U : EM} (he : V*T=T*U) (hd : T.det ≠ 0) :
    T.adjugate * V = U * T.adjugate := by
  apply matrix_cancel hd
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← he, Matrix.mul_assoc V,
    mul_adjugate, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

theorem eval_intertwine {V T U : EM} (he : V*T=T*U) (r s t : ℤ) :
    evalQ r s t V * T = T * evalQ r s t U := by
  simp only [evalQ, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, he]
  rw [← Matrix.mul_assoc V, he, Matrix.mul_assoc]

def move (T A : EM) := T.adjugate * A * T

theorem move_twisted {V T U A : EM} (he : V*T=T*U) (hd : T.det ≠ 0)
    (h : A*V=w • (V*A)) :
    move T A * U = w • (U * move T A) := by
  have ht := adj_intertwine he hd
  unfold move
  rw [Matrix.mul_assoc, ← he, ← Matrix.mul_assoc, Matrix.mul_assoc T.adjugate,
    h, Matrix.mul_smul, ← Matrix.mul_assoc T.adjugate, ht, Matrix.smul_mul,
    Matrix.mul_assoc U, Matrix.mul_assoc U]

theorem move_det (T A : EM) : (move T A).det = T.det^3*A.det := by
  rw [move, det_mul, det_mul, det_adjugate, Fintype.card_fin]
  norm_num
  ring

theorem move_product (T A B : EM) :
    move T A * move T B = T.det • move T (A*B) := by
  unfold move
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (T.adjugate*A) T,
    mul_adjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_assoc T.adjugate A]

theorem move_bar {T : EM} (ht : bar T=T) (A : EM) :
    bar (move T A) = move T (bar A) := by
  have hh : bar T.adjugate = T.adjugate := by
    exact ((starRingEnd Eis).map_adjugate T).trans (congrArg Matrix.adjugate ht)
  rw [move,_root_.map_mul,_root_.map_mul,hh,ht,move]

theorem move_eval {T A V U : EM} {r s t : ℤ} (ht : bar T=T) (he : V*T=T*U)
    (ha : A*bar A = evalQ r s t V) :
    move T A * bar (move T A) = T.det^2 • evalQ r s t U := by
  rw [move_bar ht,move_product,ha,move, Matrix.mul_assoc,eval_intertwine he,
    ← Matrix.mul_assoc,adjugate_mul, Matrix.smul_mul,Matrix.one_mul,smul_smul,pow_two]

theorem embed_det (T : Mat) : (embed T).det = (T.det:Eis) :=
  ((Int.castRingHom Eis).map_det T).symm

end ThreeCubesResearch.Spin
