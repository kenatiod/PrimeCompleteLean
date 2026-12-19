from pathlib import Path
p = Path(__file__).resolve().parent
s = (p/'Challenge.lean').read_text()
lists = s[s.index('set_option maxRecDepth'):s.index('/-- Cardinalities')]
thm = s[s.index('theorem enumeration'):].split('by sorry')[0] + 'by'
print((p/'Count.lean.in').read_text().replace('-- INSERT LISTS',lists).replace('-- INSERT ENUMERATION',thm))
