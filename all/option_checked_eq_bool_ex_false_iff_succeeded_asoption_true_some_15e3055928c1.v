(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_60_theories_Data_Checked.v
   Target lemma: succeeded_iff_exists_asOption
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_15e3055928c1.
Require Import Coq.Init.Datatypes.

Require Import Coq.Bool.Bool.

Require Import Coq.Init.Specif.

Require Import ExtLib.Data.Checked.

Section Checked_Properties.

Context {T : Type}.

Context {F : T -> Type}.

Arguments Checked {T} {F} o.

Definition checked_payload (o : option T) (d : Checked o)
    : match o with
      | None => unit
      | Some v => F v
      end :=
    match d in Checked o
          return match o with
                 | None => unit
                 | Some v => F v
                 end
    with
    | Success _ pf => pf
    | Failure _ => tt
    end.

Definition payload_checked (o : option T)
    : (match o with
       | None => unit
       | Some v => F v
       end) -> Checked o :=
    match o return (match o with
                    | None => unit
                    | Some v => F v
                    end) -> Checked o with
    | None => fun _ => Failure F
    | Some v => fun pf => Success F pf
    end.

Definition checked_witness {v : T} (d : @Checked T F (Some v)) : F v :=
    checked_payload (Some v) d.

Definition checked_to_sigma_option (o : option T) (d : @Checked T F o)
    : option { v : T & F v } :=
    match d with
    | Success _ pf => Some (existT F _ pf)
    | Failure _ => None
    end.

Definition sigma_option_to_checked (x : option { v : T & F v })
    : { o : option T & Checked o } :=
    match x with
    | None => existT (fun o => Checked o) None (Failure F)
    | Some s =>
      match s with
      | existT _ v pf => existT (fun o => Checked o) (Some v) (Success F pf)
      end
    end.

Lemma asOption_eq_Some_implies_succeeded :
    forall (o : option T) (d : @Checked T F o)
           (pf : match o with
                 | None => False
                 | Some x => F x
                 end),
      @asOption T F o d = Some pf ->
      @succeeded T F o d = true.
  Proof.
    intros o d pf H.
    destruct d.
    - reflexivity.
    - destruct pf.
  Qed.

Lemma succeeded_true_implies_exists_asOption :
    forall (o : option T) (d : @Checked T F o),
      @succeeded T F o d = true ->
      exists pf : match o with
                  | None => False
                  | Some x => F x
                  end,
        @asOption T F o d = Some pf.
  Proof.
    intros o d H.
    destruct d.
    - exists f.
      reflexivity.
    - discriminate H.
  Qed.


(* Extracted target lemma. *)
Lemma succeeded_iff_exists_asOption :
    forall (o : option T) (d : @Checked T F o),
      @succeeded T F o d = true <->
      exists pf : match o with
                  | None => False
                  | Some x => F x
                  end,
        @asOption T F o d = Some pf.
  Proof.
    intros o d.
    split.
    - apply succeeded_true_implies_exists_asOption.
    - intro H.
      destruct H as [pf H].
      now apply (asOption_eq_Some_implies_succeeded o d pf).
  Qed.

End Checked_Properties.
End CoqLoad_15e3055928c1.
