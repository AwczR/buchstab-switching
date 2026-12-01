import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk18

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_0 : (checkCellSlice inv128Val 18 1 2 ((chunk18.certs.drop 0).take 1) [] && checkCellF1Slice inv128Val 18 1 2 ((chunk18.certs.drop 0).take 1) && checkCellF1RoundedSlice inv128Val 18 1 2 ((chunk18.certs.drop 0).take 1)) = true := by decide +kernel
theorem swCC_18_0 : ∀ c ∈ ((chunk18.certs.drop 0).take 1), CellCheckValid inv128Val 18 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_0).1).1
theorem swF1_18_0 : ∀ c ∈ ((chunk18.certs.drop 0).take 1), CellSmoothedF1Valid inv128Val 18 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_0).1).2
theorem swF1R_18_0 : ∀ c ∈ ((chunk18.certs.drop 0).take 1), CellSmoothedF1RoundedValid inv128Val 18 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp t_0).2

private theorem t_1 : (checkCellSlice inv128Val 18 1 2 ((chunk18.certs.drop 1).take 1) [] && checkCellF1Slice inv128Val 18 1 2 ((chunk18.certs.drop 1).take 1) && checkCellF1RoundedSlice inv128Val 18 1 2 ((chunk18.certs.drop 1).take 1)) = true := by decide +kernel
theorem swCC_18_1 : ∀ c ∈ ((chunk18.certs.drop 1).take 1), CellCheckValid inv128Val 18 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_1).1).1
theorem swF1_18_1 : ∀ c ∈ ((chunk18.certs.drop 1).take 1), CellSmoothedF1Valid inv128Val 18 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_1).1).2
theorem swF1R_18_1 : ∀ c ∈ ((chunk18.certs.drop 1).take 1), CellSmoothedF1RoundedValid inv128Val 18 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp t_1).2

private theorem t_2 : (checkCellSlice inv128Val 18 1 2 ((chunk18.certs.drop 2).take 1) [] && checkCellF1Slice inv128Val 18 1 2 ((chunk18.certs.drop 2).take 1) && checkCellF1RoundedSlice inv128Val 18 1 2 ((chunk18.certs.drop 2).take 1)) = true := by decide +kernel
theorem swCC_18_2 : ∀ c ∈ ((chunk18.certs.drop 2).take 1), CellCheckValid inv128Val 18 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_2).1).1
theorem swF1_18_2 : ∀ c ∈ ((chunk18.certs.drop 2).take 1), CellSmoothedF1Valid inv128Val 18 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_2).1).2
theorem swF1R_18_2 : ∀ c ∈ ((chunk18.certs.drop 2).take 1), CellSmoothedF1RoundedValid inv128Val 18 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp t_2).2

private theorem t_3 : (checkCellSlice inv128Val 18 1 2 ((chunk18.certs.drop 3).take 1) [] && checkCellF1Slice inv128Val 18 1 2 ((chunk18.certs.drop 3).take 1) && checkCellF1RoundedSlice inv128Val 18 1 2 ((chunk18.certs.drop 3).take 1)) = true := by decide +kernel
theorem swCC_18_3 : ∀ c ∈ ((chunk18.certs.drop 3).take 1), CellCheckValid inv128Val 18 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_3).1).1
theorem swF1_18_3 : ∀ c ∈ ((chunk18.certs.drop 3).take 1), CellSmoothedF1Valid inv128Val 18 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_3).1).2
theorem swF1R_18_3 : ∀ c ∈ ((chunk18.certs.drop 3).take 1), CellSmoothedF1RoundedValid inv128Val 18 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp t_3).2

private theorem t_4 : (checkCellSlice inv128Val 18 1 2 ((chunk18.certs.drop 4).take 1) [] && checkCellF1Slice inv128Val 18 1 2 ((chunk18.certs.drop 4).take 1) && checkCellF1RoundedSlice inv128Val 18 1 2 ((chunk18.certs.drop 4).take 1)) = true := by decide +kernel
theorem swCC_18_4 : ∀ c ∈ ((chunk18.certs.drop 4).take 1), CellCheckValid inv128Val 18 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_4).1).1
theorem swF1_18_4 : ∀ c ∈ ((chunk18.certs.drop 4).take 1), CellSmoothedF1Valid inv128Val 18 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_4).1).2
theorem swF1R_18_4 : ∀ c ∈ ((chunk18.certs.drop 4).take 1), CellSmoothedF1RoundedValid inv128Val 18 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp t_4).2

private theorem t_5 : (checkCellSlice inv128Val 18 1 2 ((chunk18.certs.drop 5).take 1) [] && checkCellF1Slice inv128Val 18 1 2 ((chunk18.certs.drop 5).take 1) && checkCellF1RoundedSlice inv128Val 18 1 2 ((chunk18.certs.drop 5).take 1)) = true := by decide +kernel
theorem swCC_18_5 : ∀ c ∈ ((chunk18.certs.drop 5).take 1), CellCheckValid inv128Val 18 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_5).1).1
theorem swF1_18_5 : ∀ c ∈ ((chunk18.certs.drop 5).take 1), CellSmoothedF1Valid inv128Val 18 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_5).1).2
theorem swF1R_18_5 : ∀ c ∈ ((chunk18.certs.drop 5).take 1), CellSmoothedF1RoundedValid inv128Val 18 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp t_5).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
