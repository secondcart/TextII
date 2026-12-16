import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 18
Title "偶数の加法についての閉性"

Introduction "偶数の加法についての閉性。定義と既習の定理を一つずつ使いましょう。"

/-- 偶数の加法についての閉性。 -/
Statement (x y : TextII.EvenInt) : ∃ n : ℤ, x.val + y.val = 2 * n := by
  Hint "xが偶数であることを利用します。"
  Hint (hidden := true) "入力例：`rcases x.property with ⟨m, hm⟩`。変数名は画面に合わせてください。"
  rcases x.property with ⟨m, hm⟩
  Hint "yが偶数であることも利用します。"
  Hint (hidden := true) "入力例：`rcases y.property with ⟨n, hn⟩`。変数名は画面に合わせてください。"
  rcases y.property with ⟨n, hn⟩
  Hint "和を表す証人を選びます。"
  Hint (hidden := true) "入力例：`refine ⟨m + n, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨m + n, ?_⟩
  Hint "二つの偶数を2の倍数として書き換えます。"
  Hint (hidden := true) "入力例：`rw [hm, hn]`。変数名は画面に合わせてください。"
  rw [hm, hn]
  Hint "分配法則で等号を証明します。"
  Hint (hidden := true) "入力例：`ring`。変数名は画面に合わせてください。"
  ring

NewTheorem TextII.evenSix

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を分解し、必要な証人や条件を取り出す。 xが偶数であることを利用します。 Lean：`rcases x.property with ⟨m, hm⟩`\n2. 仮定を分解し、必要な証人や条件を取り出す。 yが偶数であることも利用します。 Lean：`rcases y.property with ⟨n, hn⟩`\n3. 現在のゴールに対応する証明操作を行う。 和を表す証人を選びます。 Lean：`refine ⟨m + n, ?_⟩`\n4. 等式または同値を用いて書き換える。 二つの偶数を2の倍数として書き換えます。 Lean：`rw [hm, hn]`\n5. 環の演算規則で多項式の等式を確認する。 分配法則で等号を証明します。 Lean：`ring`"
