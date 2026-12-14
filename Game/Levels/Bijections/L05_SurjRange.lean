import Game.Topics.Bijections

World "Bijections"
Level 5
Title "全射と像が終域に一致すること"

Introduction "第13ワールドの像 Set.range を用いて全射の定義を別の形で表現します。"

/-- 全射と像が終域に一致すること。 -/
Statement {α β : Type*} (f : α → β) : Function.Surjective f ↔ Set.range f = Set.univ := by
  Hint "同値の二方向を分けます。"
  constructor
  Hint "全射性を仮定します。"
  intro hf
  Hint "集合の等号を所属条件の同値に帰着します。"
  apply Set.ext
  Hint "終域の任意の元 y を取ります。"
  intro y
  Hint "像の所属は存在命題、全体集合の所属は True です。"
  change (∃ x, f x = y) ↔ True
  Hint "所属条件の同値を二方向に分けます。"
  constructor
  Hint "像に属すると仮定します。"
  intro hy
  Hint "終域全体への所属は常に成立します。"
  exact True.intro
  Hint "終域全体への所属を仮定します。"
  intro hy
  Hint "全射性から入力の存在を得ます。"
  exact hf y
  Hint "逆方向：像が全体集合に一致すると仮定します。"
  intro h
  Hint "終域の任意の元 y を取ります。"
  intro y
  Hint "y が終域全体に属することを用意します。"
  have hy : y ∈ (Set.univ : Set β) := True.intro
  Hint "全体集合を像に書き換えます。"
  rw [← h] at hy
  Hint "像への所属は、出力 y を与える入力の存在そのものです。"
  exact hy


Conclusion "全射性は終域と像が一致することと同値です。"
