(* Source: extracted_lemmas-gpt/Huffman/Huffman_3_theories_Code.v
   Target lemma: hf_decode_encode_singleton_with_tail
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2492acd44519.
From Coq Require Bool.

From Coq Require Import Sorting.Permutation.

From Huffman Require Export AuxLib UniqueKey Frequency.

From Coq Require Import Lists.List.

Import ListNotations.

Inductive is_prefix : list bool -> list bool -> Prop :=
  | is_prefix_nil : forall l, is_prefix [] l
  | is_prefix_cons : forall b l1 l2,
      is_prefix l1 l2 -> is_prefix (b :: l1) (b :: l2).

Definition code (A : Type) : Type := list (A * list bool).

Fixpoint find_val (A : Type) (bits : list bool) (c : code A) : option A :=
  match c with
  | [] => None
  | (a, bits') :: c' =>
      match list_eq_dec Bool.bool_dec bits bits' with
      | left _ => Some a
      | right _ => find_val A bits c'
      end
  end.

Definition unique_prefix (A : Type) (c : code A) : Prop :=
  (forall (a1 a2 : A) (bits1 bits2 : list bool),
      In (a1, bits1) c -> In (a2, bits2) c ->
      is_prefix bits1 bits2 -> a1 = a2) /\
  unique_key c.

Definition not_null (A : Type) (c : code A) : Prop :=
  forall a : A, ~ In (a, []) c.

Fixpoint find_code (A : Type) (eq_dec : forall x y : A, {x = y} + {x <> y})
         (a : A) (c : code A) : list bool :=
  match c with
  | [] => []
  | (b, bits) :: c' =>
      match eq_dec a b with
      | left _ => bits
      | right _ => find_code A eq_dec a c'
      end
  end.

Fixpoint encode (A : Type)
         (eq_dec : forall x y : A, {x = y} + {x <> y})
         (c : code A) (m : list A) : list bool :=
  match m with
  | [] => []
  | a :: m' => find_code A eq_dec a c ++ encode A eq_dec c m'
  end.

Definition in_alphabet (A : Type) (m : list A) (c : code A) : Prop :=
  forall a : A, In a m -> exists bits : list bool, In (a, bits) c.

Fixpoint decode_aux (A : Type) (c : code A) (head : list bool) (m : list bool) :
  list A :=
  match m with
  | [] =>
      match find_val A head c with
      | Some a => [a]
      | None => []
      end
  | b :: m' =>
      match find_val A head c with
      | Some a => a :: decode_aux A c [b] m'
      | None => decode_aux A c (head ++ [b]) m'
      end
  end.

Definition decode (A : Type) (c : code A) (m : list bool) : list A :=
  decode_aux A c [] m.

Lemma hf_decode_aux_complete_codeword_with_tail :
  forall (A : Type) (c : @code A) (p bits : list bool)
         (next : bool) (tail : list bool) (a : A),
    @find_val A (p ++ bits) c = Some a ->
    (forall q b r, bits = q ++ b :: r -> @find_val A (p ++ q) c = None) ->
    @decode_aux A c p (bits ++ next :: tail) =
    a :: @decode_aux A c [next] tail.
Proof.
  intros A c p bits.
  revert p.
  induction bits as [| bit bits IH]; intros p next tail a Hfull Hpref.
  - rewrite app_nil_r in Hfull.
    simpl.
    rewrite Hfull.
    reflexivity.
  - simpl.
    assert (Hp : @find_val A p c = None).
    { specialize (Hpref [] bit bits eq_refl).
      rewrite app_nil_r in Hpref.
      exact Hpref. }
    rewrite Hp.
    apply (IH (p ++ [bit]) next tail a).
    + replace ((p ++ [bit]) ++ bits) with (p ++ bit :: bits).
      * exact Hfull.
      * rewrite <- app_assoc.
        simpl.
        reflexivity.
    + intros q b r Hqr.
      replace ((p ++ [bit]) ++ q) with (p ++ bit :: q).
      * assert (Hqr' : bit :: bits = (bit :: q) ++ b :: r).
        { rewrite Hqr.
          simpl.
          reflexivity. }
        specialize (Hpref (bit :: q) b r Hqr').
        exact Hpref.
      * rewrite <- app_assoc.
        simpl.
        reflexivity.
Qed.

Lemma hf_decode_complete_codeword_with_tail :
  forall (A : Type) (c : @code A) (bits : list bool)
         (next : bool) (tail : list bool) (a : A),
    @find_val A bits c = Some a ->
    (forall q b r, bits = q ++ b :: r -> @find_val A q c = None) ->
    @decode A c (bits ++ next :: tail) =
    a :: @decode_aux A c [next] tail.
Proof.
  intros A c bits next tail a Hfull Hpref.
  unfold decode.
  apply (@hf_decode_aux_complete_codeword_with_tail A c [] bits next tail a).
  - simpl. exact Hfull.
  - intros q b r Hqr.
    simpl.
    specialize (Hpref q b r Hqr).
    exact Hpref.
Qed.


(* Extracted target lemma. *)
Lemma hf_decode_encode_singleton_with_tail :
  forall (A : Type) (eq_dec : forall x y : A, {x = y} + {x <> y})
         (c : @code A) (a : A) (bits : list bool)
         (next : bool) (tail : list bool),
    @find_code A eq_dec a c = bits ->
    @find_val A bits c = Some a ->
    (forall q b r, bits = q ++ b :: r -> @find_val A q c = None) ->
    @decode A c (@encode A eq_dec c [a] ++ next :: tail) =
    a :: @decode_aux A c [next] tail.
Proof.
  intros A eq_dec c a bits next tail Hcode Hval Hpref.
  simpl.
  rewrite Hcode.
  rewrite <- app_assoc.
  simpl.
  apply (@hf_decode_complete_codeword_with_tail A c bits next tail a); assumption.
Qed.

End CoqLoad_2492acd44519.
