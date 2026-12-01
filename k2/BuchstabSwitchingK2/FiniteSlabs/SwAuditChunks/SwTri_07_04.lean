import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk07

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_24 : (checkCellSlice inv128Val 7 32 16 ((chunk07.certs.drop 24).take 1) ((missIds_07.drop 24).take 1) && checkCellF1Slice inv128Val 7 32 16 ((chunk07.certs.drop 24).take 1) && checkCellF1RoundedSlice inv128Val 7 32 16 ((chunk07.certs.drop 24).take 1)) = true := by decide +kernel
theorem swCC_07_24 : ∀ c ∈ ((chunk07.certs.drop 24).take 1), CellCheckValid inv128Val 7 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_24).1).1
theorem swF1_07_24 : ∀ c ∈ ((chunk07.certs.drop 24).take 1), CellSmoothedF1Valid inv128Val 7 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_24).1).2
theorem swF1R_07_24 : ∀ c ∈ ((chunk07.certs.drop 24).take 1), CellSmoothedF1RoundedValid inv128Val 7 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_24).2

private theorem t_25 : (checkCellSlice inv128Val 7 32 16 ((chunk07.certs.drop 25).take 1) ((missIds_07.drop 25).take 1) && checkCellF1Slice inv128Val 7 32 16 ((chunk07.certs.drop 25).take 1) && checkCellF1RoundedSlice inv128Val 7 32 16 ((chunk07.certs.drop 25).take 1)) = true := by decide +kernel
theorem swCC_07_25 : ∀ c ∈ ((chunk07.certs.drop 25).take 1), CellCheckValid inv128Val 7 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_25).1).1
theorem swF1_07_25 : ∀ c ∈ ((chunk07.certs.drop 25).take 1), CellSmoothedF1Valid inv128Val 7 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_25).1).2
theorem swF1R_07_25 : ∀ c ∈ ((chunk07.certs.drop 25).take 1), CellSmoothedF1RoundedValid inv128Val 7 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_25).2

private theorem t_26 : (checkCellSlice inv128Val 7 16 32 ((chunk07.certs.drop 26).take 1) ((missIds_07.drop 26).take 1) && checkCellF1Slice inv128Val 7 16 32 ((chunk07.certs.drop 26).take 1) && checkCellF1RoundedSlice inv128Val 7 16 32 ((chunk07.certs.drop 26).take 1)) = true := by decide +kernel
theorem swCC_07_26 : ∀ c ∈ ((chunk07.certs.drop 26).take 1), CellCheckValid inv128Val 7 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_26).1).1
theorem swF1_07_26 : ∀ c ∈ ((chunk07.certs.drop 26).take 1), CellSmoothedF1Valid inv128Val 7 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_26).1).2
theorem swF1R_07_26 : ∀ c ∈ ((chunk07.certs.drop 26).take 1), CellSmoothedF1RoundedValid inv128Val 7 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_26).2

private theorem t_27 : (checkCellSlice inv128Val 7 16 32 ((chunk07.certs.drop 27).take 1) ((missIds_07.drop 27).take 1) && checkCellF1Slice inv128Val 7 16 32 ((chunk07.certs.drop 27).take 1) && checkCellF1RoundedSlice inv128Val 7 16 32 ((chunk07.certs.drop 27).take 1)) = true := by decide +kernel
theorem swCC_07_27 : ∀ c ∈ ((chunk07.certs.drop 27).take 1), CellCheckValid inv128Val 7 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_27).1).1
theorem swF1_07_27 : ∀ c ∈ ((chunk07.certs.drop 27).take 1), CellSmoothedF1Valid inv128Val 7 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_27).1).2
theorem swF1R_07_27 : ∀ c ∈ ((chunk07.certs.drop 27).take 1), CellSmoothedF1RoundedValid inv128Val 7 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_27).2

private theorem t_28 : (checkCellSlice inv128Val 7 16 32 ((chunk07.certs.drop 28).take 1) ((missIds_07.drop 28).take 1) && checkCellF1Slice inv128Val 7 16 32 ((chunk07.certs.drop 28).take 1) && checkCellF1RoundedSlice inv128Val 7 16 32 ((chunk07.certs.drop 28).take 1)) = true := by decide +kernel
theorem swCC_07_28 : ∀ c ∈ ((chunk07.certs.drop 28).take 1), CellCheckValid inv128Val 7 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_28).1).1
theorem swF1_07_28 : ∀ c ∈ ((chunk07.certs.drop 28).take 1), CellSmoothedF1Valid inv128Val 7 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_28).1).2
theorem swF1R_07_28 : ∀ c ∈ ((chunk07.certs.drop 28).take 1), CellSmoothedF1RoundedValid inv128Val 7 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_28).2

private theorem t_29 : (checkCellSlice inv128Val 7 16 32 ((chunk07.certs.drop 29).take 1) ((missIds_07.drop 29).take 1) && checkCellF1Slice inv128Val 7 16 32 ((chunk07.certs.drop 29).take 1) && checkCellF1RoundedSlice inv128Val 7 16 32 ((chunk07.certs.drop 29).take 1)) = true := by decide +kernel
theorem swCC_07_29 : ∀ c ∈ ((chunk07.certs.drop 29).take 1), CellCheckValid inv128Val 7 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_29).1).1
theorem swF1_07_29 : ∀ c ∈ ((chunk07.certs.drop 29).take 1), CellSmoothedF1Valid inv128Val 7 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_29).1).2
theorem swF1R_07_29 : ∀ c ∈ ((chunk07.certs.drop 29).take 1), CellSmoothedF1RoundedValid inv128Val 7 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_29).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
