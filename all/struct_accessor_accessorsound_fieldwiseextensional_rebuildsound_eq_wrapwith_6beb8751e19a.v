(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_21_theories_Programming_With.v
   Target lemma: wrapWith_current_id_from_fieldwise
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6beb8751e19a.
Require Import Coq.Lists.List.

Import ListNotations.

Set Implicit Arguments.

Section Core.

Context {T : Type}.

Inductive Mem (U : Type) : list {x : Type & T -> x} -> Type :=
| Here : forall (a : T -> U) b,
    Mem U (existT _ U a :: b)
| Next : forall x (a : T -> x) b,
    Mem U b ->
    Mem U (existT _ x a :: b).

Fixpoint Ctor (ls : list {x : Type & T -> x}) : Type :=
  match ls with
  | [] => T
  | existT _ x _ :: b => x -> Ctor b
  end.

Fixpoint fieldOf {U : Type} {f : list {x : Type & T -> x}}
         (n : Mem U f) : T -> U :=
  match n with
  | Here a _ => a
  | Next _ i => fieldOf i
  end.

Fixpoint mem_index {U : Type} {f : list {x : Type & T -> x}}
         (n : Mem U f) : nat :=
  match n with
  | Here _ _ => 0
  | Next _ i => S (mem_index i)
  end.

Fixpoint applyRest (rec : T) (f : list {x : Type & T -> x}) : Ctor f -> T :=
  match f as f return Ctor f -> T with
  | [] => fun x => x
  | existT _ x a :: b =>
      fun acc => applyRest rec b (acc (a rec))
  end.

Fixpoint applyUntil (U : Type) (v : U) (rec : T)
         (f : list {x : Type & T -> x})
         (n : Mem U f) : Ctor f -> T :=
  match n in Mem _ f return Ctor f -> T with
  | Here a b =>
      fun c => applyRest rec b (c v)
  | Next a i =>
      fun c => applyUntil v rec i (c (a rec))
  end.

End Core.

Class Struct (T : Type) : Type := {
  fields : list {x : Type & T -> x};
  ctor : Ctor fields
}.

Class Accessor {T U : Type} {strt : Struct T} (f : T -> U) : Type := {
  acc : Mem U (@fields T strt)
}.

Definition structWith {T : Type} {strt : Struct T}
           (rec : T) {U : Type}
           (v : U) (n : Mem U (@fields T strt)) : T :=
  @applyUntil T U v rec (@fields T strt) n (@ctor T strt).

Definition wrapWith {T U : Type} {strt : Struct T}
           (t : T) (f : T -> U) (v : U)
           (accs : @Accessor T U strt f) : T :=
  @structWith T strt t U v (@acc T U strt f accs).

Definition rebuild {T : Type} {strt : Struct T} (rec : T) : T :=
  @applyRest T rec (@fields T strt) (@ctor T strt).

Fixpoint nat_eq_dec (n m : nat) : {n = m} + {n <> m}.
Proof.
  decide equality.
Defined.

Class AccessorSound {T U : Type} {strt : Struct T}
      (f : T -> U) (accs : @Accessor T U strt f) : Type := {
  accessor_sound :
    forall rec : T,
      @fieldOf T U (@fields T strt) (@acc T U strt f accs) rec = f rec
}.

Class FieldwiseExtensional (T : Type) (strt : Struct T) : Type := {
  fields_extensional :
    forall x y : T,
      (forall U (n : @Mem T U (@fields T strt)),
          @fieldOf T U (@fields T strt) n x =
          @fieldOf T U (@fields T strt) n y) ->
      x = y
}.

Class RebuildSound (T : Type) (strt : Struct T) : Type := {
  rebuild_field_sound :
    forall (rec : T) U (n : @Mem T U (@fields T strt)),
      @fieldOf T U (@fields T strt) n (@rebuild T strt rec) =
      @fieldOf T U (@fields T strt) n rec
}.

Class UpdateTargetSound (T : Type) (strt : Struct T) : Type := {
  update_target_sound :
    forall U (n : @Mem T U (@fields T strt)) (rec : T) (v : U),
      @fieldOf T U (@fields T strt) n (@structWith T strt rec U v n) = v
}.

Class UpdateOtherSound (T : Type) (strt : Struct T) : Type := {
  update_other_sound :
    forall U V
           (n : @Mem T U (@fields T strt))
           (m : @Mem T V (@fields T strt)),
      @mem_index T U (@fields T strt) n <>
      @mem_index T V (@fields T strt) m ->
      forall (rec : T) (v : U),
        @fieldOf T V (@fields T strt) m (@structWith T strt rec U v n) =
        @fieldOf T V (@fields T strt) m rec
}.

Class SetSetLaw (T : Type) (strt : Struct T) : Type := {
  structWith_set_set :
    forall U (n : @Mem T U (@fields T strt))
           (rec : T) (v1 v2 : U),
      @structWith T strt (@structWith T strt rec U v1 n) U v2 n =
      @structWith T strt rec U v2 n
}.

Class CommuteLaw (T : Type) (strt : Struct T) : Type := {
  structWith_commute :
    forall U V
           (n : @Mem T U (@fields T strt))
           (m : @Mem T V (@fields T strt)),
      @mem_index T U (@fields T strt) n <>
      @mem_index T V (@fields T strt) m ->
      forall (rec : T) (v : U) (w : V),
        @structWith T strt (@structWith T strt rec U v n) V w m =
        @structWith T strt (@structWith T strt rec V w m) U v n
}.

Lemma applyUntil_current_applyRest :
  forall (T : Type) (U : Type)
         (f : list {x : Type & T -> x})
         (n : @Mem T U f) (rec : T) (c : @Ctor T f),
    @applyUntil T U (@fieldOf T U f n rec) rec f n c =
    @applyRest T rec f c.
Proof.
  intros T U f n.
  induction n as [a b | x a b n IH]; intros rec c.
  - reflexivity.
  - simpl.
    apply IH.
Qed.

Lemma structWith_current_as_rebuild :
  forall (T : Type) (strt : Struct T) U
         (n : @Mem T U (@fields T strt)) (rec : T),
    @structWith T strt rec U (@fieldOf T U (@fields T strt) n rec) n =
    @rebuild T strt rec.
Proof.
  intros T strt U n rec.
  unfold structWith, rebuild.
  apply applyUntil_current_applyRest.
Qed.

Theorem rebuild_from_fieldwise :
  forall (T : Type) (strt : Struct T),
    @FieldwiseExtensional T strt ->
    @RebuildSound T strt ->
    forall rec : T, @rebuild T strt rec = rec.
Proof.
  intros T strt Hext Hrb rec.
  destruct Hext as [Hext0].
  destruct Hrb as [Hrb0].
  apply Hext0.
  intros U n.
  apply Hrb0.
Qed.


(* Extracted target lemma. *)
Theorem wrapWith_current_id_from_fieldwise :
  forall (T U : Type) (strt : Struct T)
         (f : T -> U) (accs : @Accessor T U strt f),
    @AccessorSound T U strt f accs ->
    @FieldwiseExtensional T strt ->
    @RebuildSound T strt ->
    forall rec : T,
      @wrapWith T U strt rec f (f rec) accs = rec.
Proof.
  intros T U strt f accs Hacc Hext Hrb rec.
  destruct Hacc as [Hacc0].
  unfold wrapWith.
  rewrite <- (Hacc0 rec).
  rewrite structWith_current_as_rebuild.
  apply (rebuild_from_fieldwise (T:=T) (strt:=strt)); assumption.
Qed.

End CoqLoad_6beb8751e19a.
