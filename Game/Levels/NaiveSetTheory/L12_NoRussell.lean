import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 12
Title "Russell の条件を満たす対象は存在しない"

Introduction "
第11問は、候補 `R` とその性質を受け取る形でした。「そんな対象が一つでもある」という仮定から、この二つをどう取り出しますか。
"

/-- Russell の条件を満たす対象は存在しない。 -/
Statement {U : Type*} (E : U → U → Prop) : ¬ ∃ R : U, TextII.RussellSpec E R := by
  Hint "存在命題の否定を示すので、まず候補があると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "`{h}` を、候補となる対象とその所属条件の組に分けます。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨R, hR⟩`"
  rcases h with ⟨R, hR⟩
  Hint "第11問に `{R}` と `{hR}` を渡すと、求める矛盾が得られます。"
  Hint (hidden := true) "入力例　`exact TextII.russellContradiction {E} {R} {hR}`"
  exact TextII.russellContradiction E R hR

NewTheorem TextII.noRussellObject
DisabledTheorem TextII.noRussellObject

Conclusion "
### 証明を振り返る
`R` の選び方によらず、`hR R` から同じ矛盾が生じます。したがって存在を仮定すれば `False` が得られます。ここでも排中律は使いません。

### 紙で考える課題
村人の一人である床屋は、自分でひげを剃らない村人全員のひげを剃り、自分で剃る村人のひげは剃らないとします。

`E x y` を「`y` が `x` のひげを剃る」と読み、床屋を `b` として規則を同値で書いてください。床屋自身に適用し、排中律を使わずに矛盾を導きましょう。「全員」の条件を外して片方向だけにしたら、同じ矛盾は出ますか。
"
