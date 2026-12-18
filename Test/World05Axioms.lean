import Game.Topics.Inference

/-! 第5回「恒真式と推論」の補助教材です。
`lake env lean Test/World05Axioms.lean` で実行できます。
`#eval` と `#print axioms` は、ゲームの入力欄の外で実行するコマンドです。
-/

-- 第2問の表と同じ順番で、true, false, true, true と表示されます。
#eval TextII.implicationBool true true
#eval TextII.implicationBool true false
#eval TextII.implicationBool false true
#eval TextII.implicationBool false false

#print axioms TextII.modusPonens
#print axioms TextII.modusTollens
-- 第2回第6問と第5回第17問で、同じ by_cases が何を使うか比べます。
#print axioms TextII.excludedMiddle
#print axioms TextII.decidableExcludedMiddle
#print axioms TextII.peirce
#print axioms TextII.doubleNeg
#print axioms TextII.impAsOr
#print axioms TextII.deMorganAnd
#print axioms TextII.deMorganOr

-- 第1問の補足。二つの原理が互いに導けることを、古典論理を追加せずに示す。
theorem TextII.peirce_iff_em :
    (∀ P Q : Prop, ((P → Q) → P) → P) ↔ (∀ P : Prop, P ∨ ¬ P) := by
  constructor
  · intro law P
    -- パースの法則で、結論に排中律そのものを選ぶ。
    apply law (P ∨ ¬ P) False
    intro hn
    right
    intro hp
    apply hn
    left
    exact hp
  · intro em P Q h
    -- 第1問の by_cases で使った原理を、ここでは仮定 em から取り出す。
    rcases em P with hp | hnp
    · exact hp
    · apply h
      intro hp
      exact False.elim (hnp hp)

#print axioms TextII.peirce_iff_em

namespace TextII.World05

-- 通常の Lean での補足。判定のない P で if を作るときに classical を使う例です。
-- 第1問の by_cases は、これを宣言しなくても使えます。
example (P : Prop) : ∃ b : Bool, (P → b = true) ∧ (¬ P → b = false) := by
  classical
  refine ⟨if P then true else false, ?_, ?_⟩
  · intro hp
    simp [hp]
  · intro hnp
    simp [hnp]

-- 第4・6問。一方向だけを取り出すと、排中律への依存も区別できます。
theorem orToImp (P Q : Prop) : (¬ P ∨ Q) → (P → Q) := by
  intro h hp
  rcases h with hnp | hq
  · exact False.elim (hnp hp)
  · exact hq

theorem notAndOfOr (P Q : Prop) : (¬ P ∨ ¬ Q) → ¬ (P ∧ Q) := by
  intro h hpq
  rcases h with hnp | hnq
  · exact hnp hpq.1
  · exact hnq hpq.2

#print axioms orToImp
#print axioms notAndOfOr

-- 第14・21問。4 の倍数なら偶数です。二つの推論に同じ整数を使えます。
example : ((4 : ℤ) ∣ 6 → Even (6 : ℤ)) ∧ Even (6 : ℤ) ∧ ¬ (4 : ℤ) ∣ 6 := by
  constructor
  · exact TextII.evenOfFour 6
  · constructor
    · exact ⟨3, rfl⟩
    · norm_num

-- 第16問。一つ目はゲームでの証明、二つ目は場合分けの根拠を仮定として受け取る別解です。
theorem witnessByCases {α : Type*} (P : Prop) (R : α → Prop) (u v : α)
    (hu : P → R u) (hv : ¬ P → R v) : ∃ x : α, R x := by
  by_cases hp : P
  exact ⟨u, hu hp⟩
  exact ⟨v, hv hp⟩

theorem witnessFromOr {α : Type*} (P : Prop) (R : α → Prop) (u v : α)
    (hu : P → R u) (hv : ¬ P → R v) (h : P ∨ ¬ P) : ∃ x : α, R x := by
  rcases h with hp | hnp
  · exact ⟨u, hu hp⟩
  · exact ⟨v, hv hnp⟩

#print axioms witnessByCases
#print axioms witnessFromOr

-- 第17問。具体的な計算で与えられる判定の例です。
#eval decide ((2 : ℕ) + 3 = 5)
#eval decide ((2 : ℕ) + 3 = 6)

-- 第20問の別解。第10問と同じく、前件の証明を順に更新して進めます。
example (P Q R : Prop) : (P → Q) → (Q → R) → P → R := by
  intro hpq hqr hp
  apply hpq at hp
  apply hqr at hp
  exact hp

end TextII.World05
