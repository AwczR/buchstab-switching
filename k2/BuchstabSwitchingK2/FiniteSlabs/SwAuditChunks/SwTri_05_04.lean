import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk05

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_24 : (checkCellSlice inv128Val 5 32 16 ((chunk05.certs.drop 24).take 1) ((missIds_05.drop 24).take 1) && checkCellF1Slice inv128Val 5 32 16 ((chunk05.certs.drop 24).take 1) && checkCellF1RoundedSlice inv128Val 5 32 16 ((chunk05.certs.drop 24).take 1)) = true := by decide +kernel
theorem swCC_05_24 : ∀ c ∈ ((chunk05.certs.drop 24).take 1), CellCheckValid inv128Val 5 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_24).1).1
theorem swF1_05_24 : ∀ c ∈ ((chunk05.certs.drop 24).take 1), CellSmoothedF1Valid inv128Val 5 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_24).1).2
theorem swF1R_05_24 : ∀ c ∈ ((chunk05.certs.drop 24).take 1), CellSmoothedF1RoundedValid inv128Val 5 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_24).2

private theorem t_25 : (checkCellSlice inv128Val 5 32 16 ((chunk05.certs.drop 25).take 1) ((missIds_05.drop 25).take 1) && checkCellF1Slice inv128Val 5 32 16 ((chunk05.certs.drop 25).take 1) && checkCellF1RoundedSlice inv128Val 5 32 16 ((chunk05.certs.drop 25).take 1)) = true := by decide +kernel
theorem swCC_05_25 : ∀ c ∈ ((chunk05.certs.drop 25).take 1), CellCheckValid inv128Val 5 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_25).1).1
theorem swF1_05_25 : ∀ c ∈ ((chunk05.certs.drop 25).take 1), CellSmoothedF1Valid inv128Val 5 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_25).1).2
theorem swF1R_05_25 : ∀ c ∈ ((chunk05.certs.drop 25).take 1), CellSmoothedF1RoundedValid inv128Val 5 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_25).2

private theorem t_26 : (checkCellSlice inv128Val 5 32 16 ((chunk05.certs.drop 26).take 1) ((missIds_05.drop 26).take 1) && checkCellF1Slice inv128Val 5 32 16 ((chunk05.certs.drop 26).take 1) && checkCellF1RoundedSlice inv128Val 5 32 16 ((chunk05.certs.drop 26).take 1)) = true := by decide +kernel
theorem swCC_05_26 : ∀ c ∈ ((chunk05.certs.drop 26).take 1), CellCheckValid inv128Val 5 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_26).1).1
theorem swF1_05_26 : ∀ c ∈ ((chunk05.certs.drop 26).take 1), CellSmoothedF1Valid inv128Val 5 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_26).1).2
theorem swF1R_05_26 : ∀ c ∈ ((chunk05.certs.drop 26).take 1), CellSmoothedF1RoundedValid inv128Val 5 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_26).2

private theorem t_27 : (checkCellSlice inv128Val 5 32 16 ((chunk05.certs.drop 27).take 1) ((missIds_05.drop 27).take 1) && checkCellF1Slice inv128Val 5 32 16 ((chunk05.certs.drop 27).take 1) && checkCellF1RoundedSlice inv128Val 5 32 16 ((chunk05.certs.drop 27).take 1)) = true := by decide +kernel
theorem swCC_05_27 : ∀ c ∈ ((chunk05.certs.drop 27).take 1), CellCheckValid inv128Val 5 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_27).1).1
theorem swF1_05_27 : ∀ c ∈ ((chunk05.certs.drop 27).take 1), CellSmoothedF1Valid inv128Val 5 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_27).1).2
theorem swF1R_05_27 : ∀ c ∈ ((chunk05.certs.drop 27).take 1), CellSmoothedF1RoundedValid inv128Val 5 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_27).2

private theorem t_28 : (checkCellSlice inv128Val 5 32 16 ((chunk05.certs.drop 28).take 1) ((missIds_05.drop 28).take 1) && checkCellF1Slice inv128Val 5 32 16 ((chunk05.certs.drop 28).take 1) && checkCellF1RoundedSlice inv128Val 5 32 16 ((chunk05.certs.drop 28).take 1)) = true := by decide +kernel
theorem swCC_05_28 : ∀ c ∈ ((chunk05.certs.drop 28).take 1), CellCheckValid inv128Val 5 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_28).1).1
theorem swF1_05_28 : ∀ c ∈ ((chunk05.certs.drop 28).take 1), CellSmoothedF1Valid inv128Val 5 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_28).1).2
theorem swF1R_05_28 : ∀ c ∈ ((chunk05.certs.drop 28).take 1), CellSmoothedF1RoundedValid inv128Val 5 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_28).2

private theorem t_29 : (checkCellSlice inv128Val 5 32 16 ((chunk05.certs.drop 29).take 1) ((missIds_05.drop 29).take 1) && checkCellF1Slice inv128Val 5 32 16 ((chunk05.certs.drop 29).take 1) && checkCellF1RoundedSlice inv128Val 5 32 16 ((chunk05.certs.drop 29).take 1)) = true := by decide +kernel
theorem swCC_05_29 : ∀ c ∈ ((chunk05.certs.drop 29).take 1), CellCheckValid inv128Val 5 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_29).1).1
theorem swF1_05_29 : ∀ c ∈ ((chunk05.certs.drop 29).take 1), CellSmoothedF1Valid inv128Val 5 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_29).1).2
theorem swF1R_05_29 : ∀ c ∈ ((chunk05.certs.drop 29).take 1), CellSmoothedF1RoundedValid inv128Val 5 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_29).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
