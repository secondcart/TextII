import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 23
Title "有限部分集合全体は可算"

Introduction "
第20問の `Finset α` の可算性を、有限部分集合全体へ移すには、第22問の単射をどの向きに使えばよいでしょうか。
"

/-- 有限部分集合全体は可算。 -/
Statement (α : Type*) [Countable α] : Countable (TextII.FiniteSubsets α) := by
  Hint (strict := true) "第20問を使い、`Finset {α}` が可算だと局所的に登録します。"
  Hint (hidden := true) (strict := true) "入力例　`letI : Countable (Finset {α}) := TextII.reviewFinsetCountable {α}`"
  letI : Countable (Finset α) := TextII.reviewFinsetCountable α
  Hint "第22問の単射の行き先は可算です。`.countable` でどちらの型の可算性を得られますか。"
  Hint (hidden := true) "入力例　`exact (TextII.finiteSubsetToFinsetInj {α}).countable`"
  exact (TextII.finiteSubsetToFinsetInj α).countable

NewTheorem TextII.finiteSubsetToFinsetInj

Conclusion "
### 紙の証明
可算なリスト全体から `Finset α` への全射があるので、`Finset α` は可算です。さらに、有限部分集合全体からそこへの単射があります。行き先の番号を使えば、異なる有限部分集合には異なる番号が付きます。

### 紙で考える課題
自然数の有限部分集合 `S` に、各 `a ∈ S` について `2^a` を足した数を対応させます。空集合には 0 を対応させます。これが全単射になる理由を、二進表示を使って説明してください。第20回第44問で扱った冪集合全体との違いは何でしょうか。
"
