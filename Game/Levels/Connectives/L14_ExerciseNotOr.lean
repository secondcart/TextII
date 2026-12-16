import Game.Topics.Connectives

World "Connectives"
Level 14
Title "選言の否定"

Introduction "
¬ (P(n) ∨ Q(n)) を日本語で読みましょう。第8問で証明した一般法則の定理 `TextII.deMorganOr` に具体的な命題を代入します。
"

/-- 選言の否定。 -/
Statement (n : ℤ) : ¬ (Even n ∨ 3 ∣ n) ↔ (¬ Even n ∧ ¬ (3 ∣ n)) := by
  Hint (strict := true) "「どちらでもない」は二つの否定の連言です。選言の否定の法則に、偶数性と 3 の倍数という二命題を代入します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.deMorganOr (Even {n}) (3 ∣ {n})`"
  exact TextII.deMorganOr (Even n) (3 ∣ n)

NewTheorem TextII.deMorganOr

Conclusion "
### 紙の証明
n が偶数か 3 の倍数なら選言が成り立ってしまうので、選言を否定すれば両方とも否定される。逆にそれぞれを否定できれば、選言のどちらが成り立っても矛盾する。
"
