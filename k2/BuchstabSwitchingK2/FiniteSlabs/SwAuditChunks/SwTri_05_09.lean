import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk05

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_54 : (checkCellSlice inv128Val 5 32 16 ((chunk05.certs.drop 54).take 1) ((missIds_05.drop 54).take 1) && checkCellF1Slice inv128Val 5 32 16 ((chunk05.certs.drop 54).take 1) && checkCellF1RoundedSlice inv128Val 5 32 16 ((chunk05.certs.drop 54).take 1)) = true := by decide +kernel
theorem swCC_05_54 : ∀ c ∈ ((chunk05.certs.drop 54).take 1), CellCheckValid inv128Val 5 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_54).1).1
theorem swF1_05_54 : ∀ c ∈ ((chunk05.certs.drop 54).take 1), CellSmoothedF1Valid inv128Val 5 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_54).1).2
theorem swF1R_05_54 : ∀ c ∈ ((chunk05.certs.drop 54).take 1), CellSmoothedF1RoundedValid inv128Val 5 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_54).2

private theorem t_55 : (checkCellSlice inv128Val 5 16 32 ((chunk05.certs.drop 55).take 1) ((missIds_05.drop 55).take 1) && checkCellF1Slice inv128Val 5 16 32 ((chunk05.certs.drop 55).take 1) && checkCellF1RoundedSlice inv128Val 5 16 32 ((chunk05.certs.drop 55).take 1)) = true := by decide +kernel
theorem swCC_05_55 : ∀ c ∈ ((chunk05.certs.drop 55).take 1), CellCheckValid inv128Val 5 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_55).1).1
theorem swF1_05_55 : ∀ c ∈ ((chunk05.certs.drop 55).take 1), CellSmoothedF1Valid inv128Val 5 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_55).1).2
theorem swF1R_05_55 : ∀ c ∈ ((chunk05.certs.drop 55).take 1), CellSmoothedF1RoundedValid inv128Val 5 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_55).2

private theorem t_56 : (checkCellSlice inv128Val 5 16 32 ((chunk05.certs.drop 56).take 1) ((missIds_05.drop 56).take 1) && checkCellF1Slice inv128Val 5 16 32 ((chunk05.certs.drop 56).take 1) && checkCellF1RoundedSlice inv128Val 5 16 32 ((chunk05.certs.drop 56).take 1)) = true := by decide +kernel
theorem swCC_05_56 : ∀ c ∈ ((chunk05.certs.drop 56).take 1), CellCheckValid inv128Val 5 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_56).1).1
theorem swF1_05_56 : ∀ c ∈ ((chunk05.certs.drop 56).take 1), CellSmoothedF1Valid inv128Val 5 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_56).1).2
theorem swF1R_05_56 : ∀ c ∈ ((chunk05.certs.drop 56).take 1), CellSmoothedF1RoundedValid inv128Val 5 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_56).2

private theorem t_57 : (checkCellSlice inv128Val 5 16 32 ((chunk05.certs.drop 57).take 1) ((missIds_05.drop 57).take 1) && checkCellF1Slice inv128Val 5 16 32 ((chunk05.certs.drop 57).take 1) && checkCellF1RoundedSlice inv128Val 5 16 32 ((chunk05.certs.drop 57).take 1)) = true := by decide +kernel
theorem swCC_05_57 : ∀ c ∈ ((chunk05.certs.drop 57).take 1), CellCheckValid inv128Val 5 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_57).1).1
theorem swF1_05_57 : ∀ c ∈ ((chunk05.certs.drop 57).take 1), CellSmoothedF1Valid inv128Val 5 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_57).1).2
theorem swF1R_05_57 : ∀ c ∈ ((chunk05.certs.drop 57).take 1), CellSmoothedF1RoundedValid inv128Val 5 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_57).2

private theorem t_58 : (checkCellSlice inv128Val 5 16 32 ((chunk05.certs.drop 58).take 1) ((missIds_05.drop 58).take 1) && checkCellF1Slice inv128Val 5 16 32 ((chunk05.certs.drop 58).take 1) && checkCellF1RoundedSlice inv128Val 5 16 32 ((chunk05.certs.drop 58).take 1)) = true := by decide +kernel
theorem swCC_05_58 : ∀ c ∈ ((chunk05.certs.drop 58).take 1), CellCheckValid inv128Val 5 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_58).1).1
theorem swF1_05_58 : ∀ c ∈ ((chunk05.certs.drop 58).take 1), CellSmoothedF1Valid inv128Val 5 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_58).1).2
theorem swF1R_05_58 : ∀ c ∈ ((chunk05.certs.drop 58).take 1), CellSmoothedF1RoundedValid inv128Val 5 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_58).2

private theorem t_59 : (checkCellSlice inv128Val 5 16 32 ((chunk05.certs.drop 59).take 1) ((missIds_05.drop 59).take 1) && checkCellF1Slice inv128Val 5 16 32 ((chunk05.certs.drop 59).take 1) && checkCellF1RoundedSlice inv128Val 5 16 32 ((chunk05.certs.drop 59).take 1)) = true := by decide +kernel
theorem swCC_05_59 : ∀ c ∈ ((chunk05.certs.drop 59).take 1), CellCheckValid inv128Val 5 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_59).1).1
theorem swF1_05_59 : ∀ c ∈ ((chunk05.certs.drop 59).take 1), CellSmoothedF1Valid inv128Val 5 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_59).1).2
theorem swF1R_05_59 : ∀ c ∈ ((chunk05.certs.drop 59).take 1), CellSmoothedF1RoundedValid inv128Val 5 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 31) ⟨8, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_59).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
