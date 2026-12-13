# 第2回「否定・連言・選言」

対応：第II巻 第2章（第15回講座、本文134〜136ページ）。教科書なしで学習可能。

| 問 | 内容 | 対応節 |
|---|---|---|
| 1 | 否定の定義と矛盾 | 2.1 |
| 2 | 命題関数と連言 | 2.2 |
| 3 | 連言から選言を導く | 2.2 |
| 4 | 選言を場合分けする | 2.2 |
| 5 | 両方真でも選言は真 | 2.2 |
| 6 | 命題の真偽による場合分け | 2.3 |
| 7 | De Morganの法則：連言の否定 | 2.3 |
| 8 | De Morganの法則：選言の否定 | 2.3 |
| 9 | 真理値表をLeanで再現する | 2.3 |
| 10 | 開区間の外側を表す | 2.3 |
| 11 | 反例：両方は成り立たないと両方とも成り立たない | 2.3 |
| 12 | 演習2.4(1)：連言 | 2.4 |
| 13 | 演習2.4(2)：選言 | 2.4 |
| 14 | 演習2.4(3)：選言の否定 | 2.4 |
| 15 | 演習2.4(4)：連言の否定 | 2.4 |
| 16 | 演習2.5：分配法則 | 2.4 |

## 真理値表（紙で確認）

| P | Q | ¬(P∧Q) | ¬P∨¬Q | ¬(P∨Q) | ¬P∧¬Q |
|---|---|---|---|---|---|
| 真 | 真 | 偽 | 偽 | 偽 | 偽 |
| 真 | 偽 | 真 | 真 | 偽 | 偽 |
| 偽 | 真 | 真 | 真 | 偽 | 偽 |
| 偽 | 偽 | 真 | 真 | 真 | 真 |

| P | Q | R | Q∨R | P∧Q | P∧R | P∧(Q∨R) | (P∧Q)∨(P∧R) |
|---|---|---|---|---|---|---|---|---|
| 真 | 真 | 真 | 真 | 真 | 真 | 真 | 真 |
| 真 | 真 | 偽 | 真 | 真 | 偽 | 真 | 真 |
| 真 | 偽 | 真 | 真 | 偽 | 真 | 真 | 真 |
| 真 | 偽 | 偽 | 偽 | 偽 | 偽 | 偽 | 偽 |
| 偽 | 真 | 真 | 真 | 偽 | 偽 | 偽 | 偽 |
| 偽 | 真 | 偽 | 真 | 偽 | 偽 | 偽 | 偽 |
| 偽 | 偽 | 真 | 真 | 偽 | 偽 | 偽 | 偽 |
| 偽 | 偽 | 偽 | 偽 | 偽 | 偽 | 偽 | 偽 |

第7問の順方向は古典論理を利用する。第8問と第16問の模範証明は排中律を必要としない。第9問は第7問と同一命題だが真理値表に対応する別の方針を練習する意図で置く。第12〜15問では一般法則の具体化や日本語の読み方を確認する。紙の課題の答えはゲームが採点するわけではない。

## 模範解答
### 1. 否定の定義と矛盾

```lean
example (P : Prop) : ¬ (P ∧ ¬ P) := by
  change (P ∧ ¬ P) → False
  intro h
  rcases h with ⟨hp, hnp⟩
  apply hnp
  exact hp
```

### 2. 命題関数と連言

```lean
example (x : ℝ) (h₀ : x > 0) (h₁ : x < 1) : TextII.inside x := by
  unfold TextII.inside
  constructor
  exact h₀
  exact h₁
```

### 3. 連言から選言を導く

```lean
example (P Q : Prop) (h : P ∧ Q) : P ∨ Q := by
  rcases h with ⟨hp, hq⟩
  left
  exact hp
```

### 4. 選言を場合分けする

```lean
example (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by
  rcases h with hp | hq
  right
  exact hp
  left
  exact hq
```

### 5. 両方真でも選言は真

```lean
example : Even (6 : ℤ) ∧ (3 ∣ (6 : ℤ)) ∧ (Even (6 : ℤ) ∨ 3 ∣ (6 : ℤ)) := by
  constructor
  refine ⟨3, ?_⟩
  norm_num
  constructor
  refine ⟨2, ?_⟩
  norm_num
  left
  refine ⟨3, ?_⟩
  norm_num
```

### 6. 命題の真偽による場合分け

```lean
example (P : Prop) : P ∨ ¬ P := by
  by_cases hp : P
  left
  exact hp
  right
  exact hp
```

### 7. De Morganの法則：連言の否定

```lean
example (P Q : Prop) : ¬ (P ∧ Q) ↔ (¬ P ∨ ¬ Q) := by
  constructor
  intro h
  by_cases hp : P
  right
  intro hq
  apply h
  constructor
  exact hp
  exact hq
  left
  exact hp
  intro h hpq
  rcases hpq with ⟨hp, hq⟩
  rcases h with hnp | hnq
  apply hnp
  exact hp
  apply hnq
  exact hq
```

### 8. De Morganの法則：選言の否定

```lean
example (P Q : Prop) : ¬ (P ∨ Q) ↔ (¬ P ∧ ¬ Q) := by
  constructor
  intro h
  constructor
  intro hp
  apply h
  left
  exact hp
  intro hq
  apply h
  right
  exact hq
  intro h
  rcases h with ⟨hnp, hnq⟩
  intro hpq
  rcases hpq with hp | hq
  apply hnp
  exact hp
  apply hnq
  exact hq
```

### 9. 真理値表をLeanで再現する

```lean
example (P Q : Prop) : ¬ (P ∧ Q) ↔ (¬ P ∨ ¬ Q) := by
  by_cases hp : P
  by_cases hq : Q
  simp [hp, hq]
  simp [hp, hq]
  by_cases hq : Q
  simp [hp, hq]
  simp [hp, hq]
```

### 10. 開区間の外側を表す

```lean
example (x : ℝ) : ¬ (x > 0 ∧ x < 1) ↔ (x ≤ 0 ∨ x ≥ 1) := by
  rw [TextII.deMorganAnd (x > 0) (x < 1)]
  rw [not_lt, not_lt]
```

### 11. 反例：両方は成り立たないと両方とも成り立たない

```lean
example : ¬ (Even (2 : ℤ) ∧ 3 ∣ (2 : ℤ)) ∧ ¬ (¬ Even (2 : ℤ) ∧ ¬ (3 ∣ (2 : ℤ))) := by
  constructor
  intro h
  rcases h with ⟨he, h3⟩
  rcases h3 with ⟨k, hk⟩
  omega
  intro h
  rcases h with ⟨hne, hn3⟩
  apply hne
  refine ⟨1, ?_⟩
  norm_num
```

### 12. 演習2.4(1)：連言

```lean
example (n : ℤ) (he : Even n) (h3 : 3 ∣ n) : Even n ∧ 3 ∣ n := by
  constructor
  exact he
  exact h3
```

### 13. 演習2.4(2)：選言

```lean
example (n : ℤ) (h : Even n ∧ 3 ∣ n) : Even n ∨ 3 ∣ n := by
  rcases h with ⟨he, h3⟩
  right
  exact h3
```

### 14. 演習2.4(3)：選言の否定

```lean
example (n : ℤ) : ¬ (Even n ∨ 3 ∣ n) ↔ (¬ Even n ∧ ¬ (3 ∣ n)) := by
  exact TextII.deMorganOr (Even n) (3 ∣ n)
```

### 15. 演習2.4(4)：連言の否定

```lean
example (n : ℤ) : ¬ (Even n ∧ 3 ∣ n) ↔ (¬ Even n ∨ ¬ (3 ∣ n)) := by
  exact TextII.deMorganAnd (Even n) (3 ∣ n)
```

### 16. 演習2.5：分配法則

```lean
example (P Q R : Prop) : P ∧ (Q ∨ R) ↔ (P ∧ Q) ∨ (P ∧ R) := by
  constructor
  intro h
  rcases h with ⟨hp, hqr⟩
  rcases hqr with hq | hr
  left
  constructor
  exact hp
  exact hq
  right
  constructor
  exact hp
  exact hr
  intro h
  rcases h with hpq | hpr
  rcases hpq with ⟨hp, hq⟩
  constructor
  exact hp
  left
  exact hq
  rcases hpr with ⟨hp, hr⟩
  constructor
  exact hp
  right
  exact hr
```
