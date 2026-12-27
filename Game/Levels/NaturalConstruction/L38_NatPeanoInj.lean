import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 38
Title "自然数のモデルで後者の等号から元の等号へ"

Introduction "
第37問に続いて、今度は第35問を自然数のモデルに適用します。`TextII.natMem` で二元循環があるとすると、どんな二つの不等式が同時に成り立ちますか。

第32問で後者の条件は確認済みです。今回は第17回の `TextII.succInjective` を使わず、順序の性質から循環を排除しましょう。
"

/-- 自然数のモデルで後者の等号から元の等号へ。 -/
Statement (m n : ℕ) (h : Nat.succ m = Nat.succ n) : m = n := by
  Hint (strict := true) "`have` で二元循環を否定しましょう。循環の仮定を `change` で二つの不等式の連言に直せば `omega` が使えます。"
  Hint (hidden := true) (strict := true) "入力例　`have hc : ∀ x y : ℕ, ¬ (TextII.natMem x y ∧ TextII.natMem y x) := by intro x y hxy; change x < y ∧ y < x at hxy; omega`"
  have hc : ∀ x y : ℕ, ¬ (TextII.natMem x y ∧ TextII.natMem y x) := by intro x y hxy; change x < y ∧ y < x at hxy; omega
  Hint "第35問の `TextII.setSuccInjective` に、第32問の `TextII.natSuccessor` と `{hc}` を渡し、後者の等式 `{h}` に適用します。"
  Hint (hidden := true) "入力例　`exact TextII.setSuccInjective TextII.natMem Nat.succ TextII.natSuccessor {hc} {h}`"
  exact TextII.setSuccInjective TextII.natMem Nat.succ TextII.natSuccessor hc h

DisabledTheorem TextII.succInjective

Conclusion "
### 証明を振り返る
`x < y` と `y < x` は両立しないので、この所属関係に二元循環はありません。第32問の後者の条件とともに第35問へ渡すと `Nat.succ` の単射性が得られ、`m = n` が従います。第36問の対と正則性の代わりに、このモデルの順序を使いました。
"
