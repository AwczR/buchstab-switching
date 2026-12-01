import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk08

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_102 : (checkCellSlice inv128Val 8 32 16 ((chunk08.certs.drop 102).take 1) ((missIds_08.drop 102).take 1) && checkCellF1Slice inv128Val 8 32 16 ((chunk08.certs.drop 102).take 1) && checkCellF1RoundedSlice inv128Val 8 32 16 ((chunk08.certs.drop 102).take 1)) = true := by decide +kernel
theorem swCC_08_102 : ∀ c ∈ ((chunk08.certs.drop 102).take 1), CellCheckValid inv128Val 8 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_102).1).1
theorem swF1_08_102 : ∀ c ∈ ((chunk08.certs.drop 102).take 1), CellSmoothedF1Valid inv128Val 8 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_102).1).2
theorem swF1R_08_102 : ∀ c ∈ ((chunk08.certs.drop 102).take 1), CellSmoothedF1RoundedValid inv128Val 8 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_102).2

private theorem t_103 : (checkCellSlice inv128Val 8 32 16 ((chunk08.certs.drop 103).take 1) ((missIds_08.drop 103).take 1) && checkCellF1Slice inv128Val 8 32 16 ((chunk08.certs.drop 103).take 1) && checkCellF1RoundedSlice inv128Val 8 32 16 ((chunk08.certs.drop 103).take 1)) = true := by decide +kernel
theorem swCC_08_103 : ∀ c ∈ ((chunk08.certs.drop 103).take 1), CellCheckValid inv128Val 8 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_103).1).1
theorem swF1_08_103 : ∀ c ∈ ((chunk08.certs.drop 103).take 1), CellSmoothedF1Valid inv128Val 8 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_103).1).2
theorem swF1R_08_103 : ∀ c ∈ ((chunk08.certs.drop 103).take 1), CellSmoothedF1RoundedValid inv128Val 8 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_103).2

private theorem t_104 : (checkCellSlice inv128Val 8 32 16 ((chunk08.certs.drop 104).take 1) ((missIds_08.drop 104).take 1) && checkCellF1Slice inv128Val 8 32 16 ((chunk08.certs.drop 104).take 1) && checkCellF1RoundedSlice inv128Val 8 32 16 ((chunk08.certs.drop 104).take 1)) = true := by decide +kernel
theorem swCC_08_104 : ∀ c ∈ ((chunk08.certs.drop 104).take 1), CellCheckValid inv128Val 8 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_104).1).1
theorem swF1_08_104 : ∀ c ∈ ((chunk08.certs.drop 104).take 1), CellSmoothedF1Valid inv128Val 8 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_104).1).2
theorem swF1R_08_104 : ∀ c ∈ ((chunk08.certs.drop 104).take 1), CellSmoothedF1RoundedValid inv128Val 8 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_104).2

private theorem t_105 : (checkCellSlice inv128Val 8 32 16 ((chunk08.certs.drop 105).take 1) ((missIds_08.drop 105).take 1) && checkCellF1Slice inv128Val 8 32 16 ((chunk08.certs.drop 105).take 1) && checkCellF1RoundedSlice inv128Val 8 32 16 ((chunk08.certs.drop 105).take 1)) = true := by decide +kernel
theorem swCC_08_105 : ∀ c ∈ ((chunk08.certs.drop 105).take 1), CellCheckValid inv128Val 8 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_105).1).1
theorem swF1_08_105 : ∀ c ∈ ((chunk08.certs.drop 105).take 1), CellSmoothedF1Valid inv128Val 8 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_105).1).2
theorem swF1R_08_105 : ∀ c ∈ ((chunk08.certs.drop 105).take 1), CellSmoothedF1RoundedValid inv128Val 8 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_105).2

private theorem t_106 : (checkCellSlice inv128Val 8 32 16 ((chunk08.certs.drop 106).take 1) ((missIds_08.drop 106).take 1) && checkCellF1Slice inv128Val 8 32 16 ((chunk08.certs.drop 106).take 1) && checkCellF1RoundedSlice inv128Val 8 32 16 ((chunk08.certs.drop 106).take 1)) = true := by decide +kernel
theorem swCC_08_106 : ∀ c ∈ ((chunk08.certs.drop 106).take 1), CellCheckValid inv128Val 8 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_106).1).1
theorem swF1_08_106 : ∀ c ∈ ((chunk08.certs.drop 106).take 1), CellSmoothedF1Valid inv128Val 8 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_106).1).2
theorem swF1R_08_106 : ∀ c ∈ ((chunk08.certs.drop 106).take 1), CellSmoothedF1RoundedValid inv128Val 8 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_106).2

private theorem t_107 : (checkCellSlice inv128Val 8 32 16 ((chunk08.certs.drop 107).take 1) ((missIds_08.drop 107).take 1) && checkCellF1Slice inv128Val 8 32 16 ((chunk08.certs.drop 107).take 1) && checkCellF1RoundedSlice inv128Val 8 32 16 ((chunk08.certs.drop 107).take 1)) = true := by decide +kernel
theorem swCC_08_107 : ∀ c ∈ ((chunk08.certs.drop 107).take 1), CellCheckValid inv128Val 8 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_107).1).1
theorem swF1_08_107 : ∀ c ∈ ((chunk08.certs.drop 107).take 1), CellSmoothedF1Valid inv128Val 8 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_107).1).2
theorem swF1R_08_107 : ∀ c ∈ ((chunk08.certs.drop 107).take 1), CellSmoothedF1RoundedValid inv128Val 8 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_107).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
