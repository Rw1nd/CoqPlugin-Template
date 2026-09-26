(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_33_theories_Relations_TransitiveClosure.v
   Target lemma: rightTrans_trans
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_659192bac7c2.
Require Import Coq.Classes.RelationClasses.

Require Import Coq.Setoids.Setoid.

Set Implicit Arguments.

Section RelationClosures.

Context {T : Type}.

Context (R : T -> T -> Prop).

Inductive makeRefl (x : T) : T -> Prop :=
| RRefl : makeRefl x x
| RStep : forall y, R x y -> makeRefl x y.

Inductive rightTrans (x y : T) : Prop :=
| RTFin : R x y -> rightTrans x y
| RTStep : forall z, rightTrans x z -> R z y -> rightTrans x y.

Inductive leftTrans (x y : T) : Prop :=
| LTFin : R x y -> leftTrans x y
| LTStep : forall z, R x z -> leftTrans z y -> leftTrans x y.

Inductive makeTrans (x y : T) : Prop :=
| TStep : R x y -> makeTrans x y
| TTrans : forall z, makeTrans x z -> makeTrans z y -> makeTrans x y.

Fixpoint leftTrans_trans x y (l : leftTrans x y) :
  forall z, leftTrans y z -> leftTrans x z :=
  match l with
  | LTFin pf => fun z pfL => LTStep pf pfL
  | LTStep pf pfL => fun z pfR => LTStep pf (@leftTrans_trans _ y pfL z pfR)
  end.

Fixpoint rightTrans_trans_acc x y (r : rightTrans x y) :
  forall z, rightTrans z x -> rightTrans z y :=
  match r with
  | RTFin pf => fun z rz => RTStep rz pf
  | RTStep rz pf => fun z rzx => RTStep (@rightTrans_trans_acc _ _ rz z rzx) pf
  end.


(* Extracted target lemma. *)
Theorem rightTrans_trans :
  forall x y z, rightTrans x y -> rightTrans y z -> rightTrans x z.
Proof.
  intros x y z hxy hyz.
  exact (@rightTrans_trans_acc y z hyz x hxy).
Qed.

End RelationClosures.
End CoqLoad_659192bac7c2.
