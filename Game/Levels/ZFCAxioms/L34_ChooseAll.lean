import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 34
Title "選択の原理：非空型の族から同時に選ぶ"

Introduction "
添字ごとに型 B i が変わることを許した関数を作ります。chooseOne は Lean 自身の Classical.choice を使用します。ZFC の選択公理を直接証明したわけではありません。
"

/-- 選択の原理：非空型の族から同時に選ぶ。 -/
Statement {ι : Type*} (B : ι → Type*) (h : ∀ i, Nonempty (B i)) : Nonempty ((i : ι) → B i) := by
  Hint (strict := true) "依存する関数そのものを証人として構成します。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨?_⟩`"
  refine ⟨?_⟩
  Hint (strict := true) "任意の添字 i に対応する型の元を作ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro i`"
  intro i
  Hint (strict := true) "各型の非空性を選択の原理に渡します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.chooseOne ({h} {i})`"
  exact TextII.chooseOne (h i)

Conclusion "
### 証明を振り返る
添字によって選ぶ値の型が異なっても、各型が非空なら一つずつ選んで依存関数にまとめられます。これが同時選択の形です。
"
