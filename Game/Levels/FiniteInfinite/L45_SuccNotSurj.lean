import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 45
Title "総仕上げ：自然数の後続写像は全射でない"

Introduction "
有限集合から自分自身への写像では、一対一に割り当てて漏れを作ることはできません。自然数の後者写像と比べましょう。

自然数全体では単射だからといって全射であるとは限りません。0に到達できないことを示します。
"

/-- 総仕上げ：自然数の後続写像は全射でない。 -/
Statement : ¬ Function.Surjective Nat.succ := by
  Hint (strict := true) "全射と仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "0に到達する入力を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} 0 with ⟨a, ha⟩`"
  rcases h 0 with ⟨a, ha⟩
  Hint (strict := true) "後続が0になることはありません。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewTheorem TextII.succInjective TextII.succNotSurjective

Conclusion "
### 証明を振り返る
自然数の後続は必ず 1 以上なので、0 には原像がありません。無限集合では自己単射が全射にならない例が生まれます。
"
