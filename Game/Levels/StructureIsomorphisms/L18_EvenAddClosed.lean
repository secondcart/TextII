import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 18
Title "偶数の加法についての閉性"

Introduction "
第17問で作った型に加法を入れたいとき、整数として足した結果が型の中に戻ることをどう確かめますか。
"

/-- 偶数の加法についての閉性。 -/
Statement (x y : TextII.EvenInt) : ∃ n : ℤ, x.val + y.val = 2 * n := by
  Hint (strict := true) "一つ目の元を 2 の倍数として表します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {x}.property with ⟨m, hm⟩`"
  rcases x.property with ⟨m, hm⟩
  Hint (strict := true) "二つ目の元も同じ形で表しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {y}.property with ⟨n, hn⟩`"
  rcases y.property with ⟨n, hn⟩
  Hint "二つの倍率から、和の倍率をどう作れますか。"
  Hint (hidden := true) "入力例　`refine ⟨{m} + {n}, ?_⟩`"
  refine ⟨m + n, ?_⟩
  Hint "両方の値を、それぞれの倍率を使って書き換えます。"
  Hint (hidden := true) "入力例　`rw [{hm}, {hn}]`"
  rw [hm, hn]
  Hint "分配法則で左右が一致することを確認します。"
  Hint (hidden := true) "入力例　`ring`"
  ring

NewTheorem TextII.evenSix

Conclusion "
### 証明を振り返る
`2m + 2n = 2(m + n)` なので、整数の加法を偶数全体に制限できます。和の値と今の証明を組にすれば、和も `TextII.EvenInt` の元です。
"
