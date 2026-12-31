import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
HTML = (ROOT / "website" / "index.html").read_text(encoding="utf-8")
JS = (ROOT / "website" / "spatial.js").read_text(encoding="utf-8")
README = (ROOT / "website" / "README.md").read_text(encoding="utf-8")

class WebsiteSpatialContractTests(unittest.TestCase):
    def test_native_webgl_renderer_has_no_external_runtime_imports(self):
        self.assertIn('getContext("webgl"', JS)
        self.assertNotIn("from 'three'", JS)
        self.assertNotIn('from "three"', JS)
        self.assertNotIn("https://", JS)

    def test_accessible_fallback_and_controls_are_present(self):
        for element_id in ("spatial-mode", "spatial-fallback", "scene-point", "scene-reset", "scene-status", "scene-help"):
            self.assertIn('id="' + element_id + '"', HTML)
        self.assertIn('option value="2d"', HTML)
        self.assertIn("WebGL unavailable", JS)

    def test_interaction_and_accessibility_contract(self):
        for token in ("pointerdown", "pointermove", "wheel", "ArrowLeft", "ArrowRight", "PageDown", "Home", "ResizeObserver"):
            self.assertIn(token, JS)
        self.assertIn("prefers-reduced-motion", (ROOT / "website" / "styles.css").read_text(encoding="utf-8"))

    def test_coordinate_mapping_is_documented_and_bounded(self):
        self.assertIn("1800", JS)
        self.assertIn("normalized log-value", HTML)
        self.assertIn("parity layer", HTML)
        self.assertIn("visualization only", README.lower())

    def test_spatial_module_loads_before_explorer(self):
        self.assertLess(HTML.index('src="./spatial.js"'), HTML.index('src="./app.js"'))

if __name__ == "__main__":
    unittest.main()
