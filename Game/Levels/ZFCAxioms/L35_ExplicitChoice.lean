import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 35
Title "共通の規則で候補を選ぶ"

Introduction "
各自然数 `n` に候補が二つ、`n` と `n + 1` があります。第34問の一般的な選択の原理に頼らず、すべての添字で通用する規則を一つ書けますか。
"

/-- 共通の規則で候補を選ぶ。 -/
Statement : ∃ c : ℕ → ℕ, ∀ n, c n = n ∨ c n = n + 1 := by
  Hint "すべての添字で同じ側の候補を選ぶとしたら、どんな関数が使えますか。"
  Hint (hidden := true) "入力例　`refine ⟨id, ?_⟩`"
  refine ⟨id, ?_⟩
  Hint "選んだ関数が規則に合うことを任意の添字で調べます。"
  Hint (hidden := true) "入力例　`intro n`"
  intro n
  Hint "入力をそのまま返す関数なら、選言のどちらを反射律で示せますか。"
  Hint (hidden := true) "入力例　`exact Or.inl rfl`"
  exact Or.inl rfl

NewTheorem TextII.explicitChoice
DisabledTheorem TextII.explicitChoice

Conclusion "
### 証明を振り返る
例えば恒等写像 `id` は、各 `n` で最初の候補を返します。いつも二番目を取る規則でも構いません。どちらも選び方を式で与えられるので、`Classical.choice` を使いません。

### 紙で考える課題
第33〜35問で、元を選ぶ情報はどこから来ましたか。Russell のたとえにならい、左右を見分けられる靴の組と、二つを区別する目印も順序も与えられていない靴下の組を比べます。各組から一つずつ選ぶとき、組が有限の場合と、任意に多くある場合に分けて考えましょう。
"
