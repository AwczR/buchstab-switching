import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_72 : (checkCellSlice inv128Val 11 8 16 ((chunk11.certs.drop 72).take 1) ((missIds_11.drop 72).take 1) && checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 72).take 1) && checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 72).take 1)) = true := by decide +kernel
theorem swCC_11_72 : ∀ c ∈ ((chunk11.certs.drop 72).take 1), CellCheckValid inv128Val 11 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_72).1).1
theorem swF1_11_72 : ∀ c ∈ ((chunk11.certs.drop 72).take 1), CellSmoothedF1Valid inv128Val 11 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_72).1).2
theorem swF1R_11_72 : ∀ c ∈ ((chunk11.certs.drop 72).take 1), CellSmoothedF1RoundedValid inv128Val 11 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_72).2

private theorem t_73 : (checkCellSlice inv128Val 11 8 16 ((chunk11.certs.drop 73).take 1) ((missIds_11.drop 73).take 1) && checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 73).take 1) && checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 73).take 1)) = true := by decide +kernel
theorem swCC_11_73 : ∀ c ∈ ((chunk11.certs.drop 73).take 1), CellCheckValid inv128Val 11 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_73).1).1
theorem swF1_11_73 : ∀ c ∈ ((chunk11.certs.drop 73).take 1), CellSmoothedF1Valid inv128Val 11 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_73).1).2
theorem swF1R_11_73 : ∀ c ∈ ((chunk11.certs.drop 73).take 1), CellSmoothedF1RoundedValid inv128Val 11 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_73).2

private theorem t_74 : (checkCellSlice inv128Val 11 8 16 ((chunk11.certs.drop 74).take 1) ((missIds_11.drop 74).take 1) && checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 74).take 1) && checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 74).take 1)) = true := by decide +kernel
theorem swCC_11_74 : ∀ c ∈ ((chunk11.certs.drop 74).take 1), CellCheckValid inv128Val 11 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_74).1).1
theorem swF1_11_74 : ∀ c ∈ ((chunk11.certs.drop 74).take 1), CellSmoothedF1Valid inv128Val 11 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_74).1).2
theorem swF1R_11_74 : ∀ c ∈ ((chunk11.certs.drop 74).take 1), CellSmoothedF1RoundedValid inv128Val 11 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_74).2

private theorem t_75 : (checkCellSlice inv128Val 11 8 16 ((chunk11.certs.drop 75).take 1) ((missIds_11.drop 75).take 1) && checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 75).take 1) && checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 75).take 1)) = true := by decide +kernel
theorem swCC_11_75 : ∀ c ∈ ((chunk11.certs.drop 75).take 1), CellCheckValid inv128Val 11 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_75).1).1
theorem swF1_11_75 : ∀ c ∈ ((chunk11.certs.drop 75).take 1), CellSmoothedF1Valid inv128Val 11 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_75).1).2
theorem swF1R_11_75 : ∀ c ∈ ((chunk11.certs.drop 75).take 1), CellSmoothedF1RoundedValid inv128Val 11 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_75).2

private theorem t_76 : (checkCellSlice inv128Val 11 8 16 ((chunk11.certs.drop 76).take 1) ((missIds_11.drop 76).take 1) && checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 76).take 1) && checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 76).take 1)) = true := by decide +kernel
theorem swCC_11_76 : ∀ c ∈ ((chunk11.certs.drop 76).take 1), CellCheckValid inv128Val 11 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_76).1).1
theorem swF1_11_76 : ∀ c ∈ ((chunk11.certs.drop 76).take 1), CellSmoothedF1Valid inv128Val 11 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_76).1).2
theorem swF1R_11_76 : ∀ c ∈ ((chunk11.certs.drop 76).take 1), CellSmoothedF1RoundedValid inv128Val 11 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_76).2

private theorem t_77 : (checkCellSlice inv128Val 11 8 16 ((chunk11.certs.drop 77).take 1) ((missIds_11.drop 77).take 1) && checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 77).take 1) && checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 77).take 1)) = true := by decide +kernel
theorem swCC_11_77 : ∀ c ∈ ((chunk11.certs.drop 77).take 1), CellCheckValid inv128Val 11 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_77).1).1
theorem swF1_11_77 : ∀ c ∈ ((chunk11.certs.drop 77).take 1), CellSmoothedF1Valid inv128Val 11 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_77).1).2
theorem swF1R_11_77 : ∀ c ∈ ((chunk11.certs.drop 77).take 1), CellSmoothedF1RoundedValid inv128Val 11 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_77).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
