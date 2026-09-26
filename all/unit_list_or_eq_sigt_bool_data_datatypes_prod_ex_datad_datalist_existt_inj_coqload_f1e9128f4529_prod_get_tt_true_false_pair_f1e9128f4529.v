(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_40_theories_Generic_DerivingData.v
   Target lemma: dataList_cases
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f1e9128f4529.
Require Import String List.

Require Import ExtLib.Data.HList.

Require Import Coq.Logic.FunctionalExtensionality.

Set Implicit Arguments.

Inductive data T : (T -> Type) -> Type :=
  | Inj : forall X, Type -> data X
  | Get : forall X, T -> data X
  | Prod : forall X, data X -> data X -> data X
  | Sigma : forall X (S : Type), (S -> data X) -> data X
  | Pi : forall X (S : Type), (S -> data X) -> data X.

Fixpoint dataD {T} {X : T -> Type} (d : data X) : Type :=
  match d with
  | Inj _ x => x
  | Get _ i => X i
  | Prod l r => prod (dataD l) (dataD r)
  | Sigma s => @sigT _ (fun v => dataD (s v))
  | Pi s => forall v : _, dataD (s v)
  end.

Fixpoint dataP {T} {X : T -> Type} (d : data X) (R : Type) : Type :=
  match d with
  | Inj _ x => x -> R
  | Get _ x => X x -> R
  | Prod l r => dataP l (dataP r R)
  | Sigma s => forall i : _, dataP (s i) R
  | Pi s => (forall i : _, dataD (s i)) -> R
  end.

Fixpoint dataMatch {T} {X : T -> Type} (d : data X) {struct d} :
  forall R : Type, dataP d R -> dataD d -> R :=
  match d as d return (forall R : Type, dataP d R -> dataD d -> R) with
  | Inj _ _ => fun _ p => p
  | Get _ _ => fun _ p => p
  | Prod l r =>
      fun _ p v => dataMatch r _ (dataMatch l _ p (fst v)) (snd v)
  | Sigma d =>
      fun _ p v =>
      match v with
      | existT _ x y => dataMatch (d x) _ (p x) y
      end
  | Pi d => fun _ p v => p v
  end.

Definition dataList (a : Type) : @data unit (fun _ => list a) :=
  @Sigma unit (fun _ => list a) bool
    (fun x =>
       match x with
       | true => @Inj unit (fun _ => list a) unit
       | false =>
           @Prod unit (fun _ => list a)
             (@Inj unit (fun _ => list a) a)
             (@Get unit (fun _ => list a) tt)
       end).

Definition dataPExt {T} {X : T -> Type} (d : data X) (R : Type)
           (p q : dataP d R) : Prop :=
  forall v : dataD d, dataMatch d R p v = dataMatch d R q v.

Fixpoint dataEncode {T} {X : T -> Type} (d : data X) {struct d} :
  forall R : Type, (dataD d -> R) -> dataP d R :=
  match d as d return (forall R : Type, (dataD d -> R) -> dataP d R) with
  | Inj _ _ => fun _ f => f
  | Get _ _ => fun _ f => f
  | Prod l r =>
      fun R f =>
        dataEncode (R := dataP r R) l
          (fun x => dataEncode (R := R) r (fun y => f (x, y)))
  | Sigma s =>
      fun R f i =>
        dataEncode (R := R) (s i)
          (fun y => f (existT _ i y))
  | Pi s =>
      fun _ f v => f v
  end.

Definition dataToFun {T} {X : T -> Type} (d : data X) (R : Type)
           (p : dataP d R) : dataD d -> R :=
  dataMatch d R p.

Definition dataList_to_sum {a : Type}
           (v : dataD (dataList a)) : unit + (a * list a) :=
  match v with
  | existT _ true _ => inl tt
  | existT _ false p => inr p
  end.

Definition sum_to_dataList {a : Type}
           (s : unit + (a * list a)) : dataD (dataList a) :=
  match s with
  | inl _ => existT _ true tt
  | inr p => existT _ false p
  end.

Definition list_to_dataList {a : Type}
           (l : list a) : dataD (dataList a) :=
  match l with
  | nil => existT _ true tt
  | cons x xs => existT _ false (x, xs)
  end.

Definition dataList_to_list {a : Type}
           (v : dataD (dataList a)) : list a :=
  match v with
  | existT _ true _ => nil
  | existT _ false p => cons (fst p) (snd p)
  end.

Definition dataList_payload {a : Type}
           (v : dataD (dataList a)) : option (a * list a) :=
  match v with
  | existT _ true _ => None
  | existT _ false p => Some p
  end.


(* Extracted target lemma. *)
Lemma dataList_cases :
  forall (a : Type) (v : dataD (dataList a)),
    v = (existT _ true tt : dataD (dataList a)) \/
    exists x xs, v = (existT _ false (x, xs) : dataD (dataList a)).
Proof.
  intros a [b x].
  destruct b.
  - left.
    destruct x.
    reflexivity.
  - destruct x as [h t].
    right.
    exists h.
    exists t.
    reflexivity.
Qed.

End CoqLoad_f1e9128f4529.
