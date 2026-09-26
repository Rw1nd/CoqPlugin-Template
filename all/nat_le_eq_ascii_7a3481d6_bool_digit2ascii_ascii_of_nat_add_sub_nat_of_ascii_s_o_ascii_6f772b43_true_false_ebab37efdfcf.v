(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_6_theories_Data_Char.v
   Target lemma: digit2ascii_ge10
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ebab37efdfcf.
Require Import Coq.Strings.Ascii.

Require Import ExtLib.Data.Bool.

Require Import ExtLib.Tactics.Consider.

Require Import ExtLib.Core.RelDec.

Export Ascii.

Require Import Coq.micromega.Lia.

Definition digit2ascii (n : nat) : Ascii.ascii :=
  match n with
  | 0 => "0"
  | 1 => "1"
  | 2 => "2"
  | 3 => "3"
  | 4 => "4"
  | 5 => "5"
  | 6 => "6"
  | 7 => "7"
  | 8 => "8"
  | 9 => "9"
  | n => ascii_of_nat (n - 10 + nat_of_ascii "A")
  end%char.

Definition chr_newline : ascii := Eval compute in ascii_of_nat 10.


(* Extracted target lemma. *)
Lemma digit2ascii_ge10 :
  forall n, 10 <= n ->
    digit2ascii n = ascii_of_nat (n - 10 + nat_of_ascii "A"%char).
Proof.
  intros n H.
  destruct n as [|n]; simpl; [lia|].
  destruct n as [|n]; simpl; [lia|].
  destruct n as [|n]; simpl; [lia|].
  destruct n as [|n]; simpl; [lia|].
  destruct n as [|n]; simpl; [lia|].
  destruct n as [|n]; simpl; [lia|].
  destruct n as [|n]; simpl; [lia|].
  destruct n as [|n]; simpl; [lia|].
  destruct n as [|n]; simpl; [lia|].
  destruct n as [|n]; simpl; [lia|].
  reflexivity.
Qed.

End CoqLoad_ebab37efdfcf.
