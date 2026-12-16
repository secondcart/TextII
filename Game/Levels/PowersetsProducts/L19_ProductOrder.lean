import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 19
Title "直積は一般に交換できない"

Introduction "1 だけの集合と 2 だけの集合を使います。(1,2) は一方の直積に属しますが、逆順の直積には属しません。両方の元の型は ℕ なので等号で比較できます。\n補助命題は `have hp : ((1, 2) : ℕ × ℕ) ∈ Set.prod ({1} : Set ℕ) ({2} : Set ℕ) := ⟨Set.mem_singleton_iff.mpr rfl, Set.mem_singleton_iff.mpr rfl⟩` と書けます。"

/-- 直積は一般に交換できない。表示された命題を証明してください。 -/
Statement : Set.prod ({1} : Set ℕ) ({2} : Set ℕ) ≠ Set.prod ({2} : Set ℕ) ({1} : Set ℕ) := by
  Hint "二つの直積が等しいと仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint (strict := true) "後で利用する中間結果を証明する。"
  Hint (hidden := true) "`have` で (1,2) が最初の直積に属することを示します。両成分の一点集合への所属を反射律で組み立てます。コードは導入の説明に従い、半角波括弧で一点集合を記述します。"
  have hp : ((1, 2) : ℕ × ℕ) ∈ Set.prod ({1} : Set ℕ) ({2} : Set ℕ) := ⟨Set.mem_singleton_iff.mpr rfl, Set.mem_singleton_iff.mpr rfl⟩
  Hint "集合の等号 h を使い、hp を逆順の直積への所属に書き換えます。"
  Hint (hidden := true) "入力例：`rw [h] at hp`。変数名は画面に合わせてください。"
  rw [h] at hp
  Hint "仮定 hp の直積の定義を展開します。"
  Hint (hidden := true) "入力例：`change (1 : ℕ) ∈ (\\{2} : Set ℕ) ∧ (2 : ℕ) ∈ (\\{1} : Set ℕ) at hp`。変数名は画面に合わせてください。"
  change (1 : ℕ) ∈ ({2} : Set ℕ) ∧ (2 : ℕ) ∈ ({1} : Set ℕ) at hp
  Hint (strict := true) "第一成分が 2 の一点集合に属するなら 1 = 2 です。"
  Hint (hidden := true) "入力例：`have hbad : (1 : ℕ) = 2 := Set.mem_singleton_iff.mp hp.1`。変数名は画面に合わせてください。"
  have hbad : (1 : ℕ) = 2 := Set.mem_singleton_iff.mp hp.1
  Hint "1 = 2 は矛盾です。"
  Hint (hidden := true) "入力例：`norm_num at hbad`。変数名は画面に合わせてください。"
  norm_num at hbad

Conclusion "直積は一般には交換法則を満たしません。異なる型ではそもそも直接比較できない場合もあります。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 二つの直積が等しいと仮定します。 Lean：`intro h`\n2. 後で利用する中間結果を証明する。 Lean：`have hp : ((1, 2) : ℕ × ℕ) ∈ Set.prod ({1} : Set ℕ) ({2} : Set ℕ) := ⟨Set.mem_singleton_iff.mpr rfl, Set.mem_singleton_iff.mpr rfl⟩`\n3. 等式または同値を用いて書き換える。 集合の等号 h を使い、hp を逆順の直積への所属に書き換えます。 Lean：`rw [h] at hp`\n4. 定義上等しい具体的な式に読み替える。 仮定 hp の直積の定義を展開します。 Lean：`change (1 : ℕ) ∈ ({2} : Set ℕ) ∧ (2 : ℕ) ∈ ({1} : Set ℕ) at hp`\n5. 後で利用する中間結果を証明する。 第一成分が 2 の一点集合に属するなら 1 = 2 です。 Lean：`have hbad : (1 : ℕ) = 2 := Set.mem_singleton_iff.mp hp.1`\n6. 具体的な数値を計算する。 1 = 2 は矛盾です。 Lean：`norm_num at hbad`"
