import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 45
Title "自然数の後続写像は全射でない"

Introduction "
第44問で後続写像は単射だと分かりました。第42問の結論も成り立つでしょうか。後続写像では届かない自然数を探しましょう。
"

/-- 自然数の後続写像は全射でない。 -/
Statement : ¬ Function.Surjective Nat.succ := by
  Hint "全射と仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "後続写像の出力には現れないと思う自然数を選び、全射性をその数に使ってみましょう。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} 0 with ⟨a, ha⟩`"
  rcases h 0 with ⟨a, ha⟩
  Hint "取り出した等式は、自然数の後続について成り立ちますか。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTheorem TextII.succInjective

Conclusion "
### 証明を振り返る
どの自然数の後続も 1 以上なので、0 には原像がありません。第44問と合わせると、自然数の後続写像は単射でありながら全射ではありません。第42問で全体が有限だという仮定が効いていたことが分かります。

### 紙で考える課題
有限集合の自己写像が全射なら単射でもあることを、第42問を使って説明してください。さらに自然数全体では、全射でありながら単射ではない自己写像を一つ作り、両方の性質を確かめてください。
"
