import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 18
Title "偶数の加法についての閉性"

Introduction "
整数 n を偶数 2n に送ります。値を偶数の部分型に入れるには偶数である証明が必要です。二つの値を比べるときには整数の等式に戻せます。

xが偶数であることを利用します。
"

/-- 偶数の加法についての閉性。 -/
Statement (x y : TextII.EvenInt) : ∃ n : ℤ, x.val + y.val = 2 * n := by
  Hint (strict := true) "xが偶数であることを利用します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {x}.property with ⟨m, hm⟩`"
  rcases x.property with ⟨m, hm⟩
  Hint (strict := true) "yが偶数であることも利用します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {y}.property with ⟨n, hn⟩`"
  rcases y.property with ⟨n, hn⟩
  Hint (strict := true) "和を表す証人を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{m} + {n}, ?_⟩`"
  refine ⟨m + n, ?_⟩
  Hint (strict := true) "二つの偶数を2の倍数として書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{hm}, {hn}]`"
  rw [hm, hn]
  Hint (strict := true) "分配法則で等号を証明します。"
  Hint (hidden := true) (strict := true) "入力例　`ring`"
  ring

NewTheorem TextII.evenSix

Conclusion "
### 証明を振り返る
二つの偶数を 2m、2n と書けば和は 2(m + n) です。和が再び偶数になるので、偶数の型の中で加法を定められます。
"
