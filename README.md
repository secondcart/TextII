# Lean 4で学ぶ集合・論理・数学基礎（TextII）

[TextI（前作）](https://github.com/secondcart/TextI) の続編として、数学科新入生向けの第1〜29ワールド（命題と真理値、否定・連言・選言、含意と同値、量化記号、恒真式と推論、集合と要素、集合演算、集合族と添字、冪集合と直積、二項関係、同値関係と商集合、順序関係、写像、単射・全射・全単射、像と逆像、合成と単射・全射、有限集合と無限集合、濃度と全単射、可算集合、非可算集合、Cantorの定理、素朴な集合論の限界、ZFCの公理を眺める、選択公理、自然数を集合から作る、整数・有理数・実数の構成、構造として数学を見る、基本演習、発展演習）を収録したゲームソースです。全996問。数学的な意味とLeanの操作を対応づけることを重視します。前作を学んでからの利用を推奨します。別の教科書は不要です。

## 学習範囲

全29ワールド・996問。既存の順序を維持しています。

| 回 | 内容 | 問題数 | 教員向け資料 |
|---|---|---:|---|
| 1 | 命題と真理値 | 16 | [学習順序・解答](docs/solutions.md) |
| 2 | 否定・連言・選言 | 16 | [学習順序・解答](docs/world02.md) |
| 3 | 含意と同値 | 17 | [学習順序・解答](docs/world03.md) |
| 4 | 量化記号 | 25 | [学習順序・解答](docs/world04.md) |
| 5 | 恒真式と推論 | 21 | [学習順序・解答](docs/world05.md) |
| 6 | 集合と要素 | 24 | [学習順序・解答](Test/ModelSolutions.lean) |
| 7 | 集合演算 | 20 | [学習順序・解答](docs/world07.md) |
| 8 | 集合族と添字 | 27 | [学習順序・解答](Test/ModelSolutions.lean) |
| 9 | 冪集合と直積 | 29 | [学習順序・解答](docs/world09.md) |
| 10 | 二項関係 | 29 | [学習順序・解答](docs/world10.md) |
| 11 | 同値関係と商集合 | 33 | [学習順序・解答](docs/world11.md) |
| 12 | 順序関係 | 41 | [学習順序・解答](docs/world12.md) |
| 13 | 写像 | 34 | [学習順序・解答](docs/world13.md) |
| 14 | 単射・全射・全単射 | 32 | [学習順序・解答](docs/world14.md) |
| 15 | 像と逆像 | 38 | [学習順序・解答](docs/world15.md) |
| 16 | 合成と単射・全射 | 34 | [学習順序・解答](docs/world16.md) |
| 17 | 有限集合と無限集合 | 45 | [学習順序・解答](docs/world17.md) |
| 18 | 濃度と全単射 | 53 | [学習順序・解答](docs/world18.md) |
| 19 | 可算集合 | 56 | [学習順序・解答](docs/world19.md) |
| 20 | 非可算集合 | 44 | [学習順序・解答](docs/world20.md) |
| 21 | Cantorの定理 | 33 | [学習順序・解答](docs/world21.md) |
| 22 | 素朴な集合論の限界 | 27 | [学習順序・解答](docs/world22.md) |
| 23 | ZFCの公理を眺める | 35 | [学習順序・解答](docs/world23.md) |
| 24 | 選択公理 | 42 | [学習順序・解答](docs/world24.md) |
| 25 | 自然数を集合から作る | 44 | [学習順序・解答](docs/world25.md) |
| 26 | 整数・有理数・実数の構成 | 66 | [学習順序・解答](docs/world26.md) |
| 27 | 構造として数学を見る | 39 | [学習順序・解答](docs/world27.md) |
| 28 | 基本演習 | 39 | [学習順序・解答](docs/world28.md) |
| 29 | 発展演習 | 37 | [学習順序・解答](docs/world29.md) |

解答資料は復習・教員向けです。初回はゲーム内の段階ヒントを利用してください。

## WSL2でのビルド

前作と同じ Lean v4.36.0 を指定しています。elan を導入済みの環境を想定します。ZIPを展開して `TextII` ディレクトリに移動し、以下を実行します。

```bash
lake update -R --keep-toolchain
lake exe cache get
python3 scripts/check_project.py
lake build
lake env lean Test/ModelSolutions.lean
lake build GameServer
python3 scripts/patch_gamedata_compat.py
```

生成された `lake-manifest.json` は再現性のため新規リポジトリにコミットすることを推奨します。依存関係のダウンロードにはネット接続が必要です。ローカル起動には前作と同じ leangame クライアント／サーバーを利用できます。クライアントの設定・起動方法はその環境に従い、このディレクトリをゲームとして登録してください。

## GitHub Actions・公開

1. 前作とは別の空のGitHubリポジトリ（例: `secondcart/TextII`）を作成する。
2. 展開したソースをコミットし、mainにpushする。
3. Actions の `build-and-deploy` が成功することを確認する。`build-for-server-import` に含まれる `game.zip` がビルド済みの成果物。
4. 前作と同じく https://adam.math.hhu.de/import で新しいリポジトリをインポートする。
5. 公開後、第1ワールドの全ステージをTypewriterで確認する。公開URLはインポートが成功してから確認する。

この配布ZIPはソースであり、ビルド済みgame.zipではありません。Leanのコンパイル、GameServerでの動作確認は未実施です。

## 開発用資料

- `docs/curriculum.md`：章との対応、教育設計、検証範囲
- `docs/solutions.md`：全問の模範解答
- `Test/ModelSolutions.lean`：模範解答を一括で型検査するファイル
- `scripts/check_project.py`：静的な整合性チェック
- `scripts/patch_gamedata_compat.py`：theorems/lemmas互換処理

次のワールドを作る場合は `Game/Levels` に追加し、`Game.lean` の import と `Dependency` を更新します。前作のソースには変更を加えていません。

## 第2ワールド：否定・連言・選言

全16問。学習順序・真理値表・模範解答は [docs/world02.md](docs/world02.md) を参照してください。前回のメモリ対策を維持し、WSL2では `LEAN_NUM_THREADS=1 lake build` を推奨します。

## 第3ワールド：含意と同値

全17問。第1〜3ワールド計49問。学習順序・真理値表・模範解答は [docs/world03.md](docs/world03.md) を参照してください。

## 第4ワールド：量化記号

全25問。第1〜4ワールド計74問。学習順序・確認テスト・模範解答は [docs/world04.md](docs/world04.md) を参照してください。

## 第5ワールド：恒真式と推論

全21問。第1〜5ワールド計95問。学習順序・確認テスト・模範解答は [docs/world05.md](docs/world05.md) を参照してください。`lake env lean Test/World05Axioms.lean` で真理値の計算と公理の依存関係を確認できます。

## 第6ワールド：集合と要素

全24問。第1〜6ワールド計119問。学習順序・確認問題・模範解答は [Test/ModelSolutions.lean](Test/ModelSolutions.lean) を参照してください。

## 第7ワールド：集合演算

全20問。第1〜7ワールド計139問。学習順序・確認問題・模範解答は [docs/world07.md](docs/world07.md) を参照してください。

## 第8ワールド：集合族と添字

全27問。第1〜8ワールド計166問。学習順序・確認問題・模範解答は [Test/ModelSolutions.lean](Test/ModelSolutions.lean) を参照してください。

## 第9ワールド：冪集合と直積

全29問。第1〜9ワールド計195問。学習順序・模範解答は [docs/world09.md](docs/world09.md) を参照してください。

## 第10ワールド：二項関係

全29問。第1〜10ワールド計224問。[docs/world10.md](docs/world10.md) に学習順序と模範解答を収録。`lake env lean Test/World10Supplement.lean` で補助教材を確認できます。

## 第11ワールド：同値関係と商集合

全33問。第1〜11ワールド計257問。[docs/world11.md](docs/world11.md) に学習順序と模範解答を収録。`lake env lean Test/World11Supplement.lean` で補助教材を確認できます。

## 第12ワールド：順序関係

全41問。第1〜12ワールド計298問。[docs/world12.md](docs/world12.md) に学習順序と模範解答を収録。`lake env lean Test/World12Supplement.lean` で補助教材を確認できます。

## 第13ワールド：写像

全34問。第1〜13ワールド計332問。[docs/world13.md](docs/world13.md) に学習順序と模範解答を収録。`lake env lean Test/World13Supplement.lean` で補助教材を確認できます。

## 第14ワールド：単射・全射・全単射

全32問。第1〜14ワールド計364問。[docs/world14.md](docs/world14.md) に学習順序と模範解答を収録。`lake env lean Test/World14Supplement.lean` で補助教材を確認できます。

## 第15ワールド：像と逆像

全38問。第1〜15ワールド計402問。[docs/world15.md](docs/world15.md) に学習順序と模範解答を収録。`lake env lean Test/World15Supplement.lean` で補助教材を確認できます。

## 第16ワールド：合成と単射・全射

全34問。第1〜16ワールド計436問。[docs/world16.md](docs/world16.md) に学習順序と模範解答を収録。`lake env lean Test/World16Supplement.lean` で補助教材を確認できます。

## 第17ワールド：有限集合と無限集合

全45問。第1〜17ワールド計481問。[docs/world17.md](docs/world17.md) に学習順序と模範解答を収録。`lake env lean Test/World17Supplement.lean` で補助教材を確認できます。

## 第18ワールド：濃度と全単射

全53問。第1〜18ワールド計534問。[docs/world18.md](docs/world18.md) に学習順序と模範解答を収録。`lake env lean Test/World18Supplement.lean` で補助教材を確認できます。

## 第19ワールド：可算集合

全56問。第1〜19ワールド計590問。[docs/world19.md](docs/world19.md) に学習順序と模範解答を収録。

## 第20ワールド：非可算集合

全44問。第1〜20ワールド計634問。[docs/world20.md](docs/world20.md) に学習順序と模範解答を収録。

## 第21ワールド：Cantorの定理

全33問。第1〜21ワールド計667問。[docs/world21.md](docs/world21.md) に学習順序と模範解答を収録。

## 第22ワールド：素朴な集合論の限界

全27問。第1〜22ワールド計694問。[docs/world22.md](docs/world22.md) に学習順序と模範解答を収録。

## 第23ワールド：ZFCの公理を眺める

全35問。第1〜23ワールド計729問。[docs/world23.md](docs/world23.md) に学習順序と模範解答を収録。

## 第24ワールド：選択公理

全42問。第1〜24ワールド計771問。[docs/world24.md](docs/world24.md) に学習順序と模範解答を収録。

## 第25ワールド：自然数を集合から作る

全44問。第1〜25ワールド計815問。[docs/world25.md](docs/world25.md) に学習順序と模範解答を収録。

## 第26ワールド：整数・有理数・実数の構成

全66問。第1〜26ワールド計881問。[docs/world26.md](docs/world26.md) に学習順序と模範解答を収録。

## 第27ワールド：構造として数学を見る

全39問。第1〜27ワールド計920問。[docs/world27.md](docs/world27.md) に学習順序と模範解答を収録。

## 第28ワールド：基本演習

全39問。第1〜28ワールド計959問。[docs/world28.md](docs/world28.md) に学習順序と模範解答を収録。

## 第29ワールド：発展演習

全37問。第1〜29ワールド計996問。[docs/world29.md](docs/world29.md) に学習順序と模範解答を収録。
